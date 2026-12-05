import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

-- Proof method and certificates: @Medrov (merged proof of small_values.R1.H1.R1.H1.R1.H4); restated here for the 11-vertex half.

/-! Soundness of density-constrained minimum-degree extension certificates for the eleven- and
twelve-vertex cases. Supplying certificates for the two finite classifications implies H4. -/

/- Cutoffs and extension rules for the last two orders of the small graph covering. -/
namespace Astra1182.Large
def literal {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | m+1 => f (m+1)

theorem literal_eq {α : Type} (n : Nat) (f : Nat → α) : literal n f = f n := by
  cases n <;> rfl

def upper (N : Nat) : Nat := if N=11 then 32 else 43
def threshold (N : Nat) (k : Nat) : Nat :=
  if N=11 then
    match k with
    | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 7 | 6 => 10 | 7 => 14 | 8 => 18
    | 9 => 22 | 10 => 27 | 11 => 32 | _ => 0
  else
    match k with
    | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 8 | 6 => 11 | 7 => 15 | 8 => 19
    | 9 => 24 | 10 => 30 | 11 => 36 | 12 => 43 | _ => 0

def pair (N t i j : Nat) := let a:=min i j; let b:=max i j
  decide (i≠j) && t.testBit (a*(2*N-1-a)/2 + b-a-1)
def augment (N n t h i j : Nat) := if i=j then false else
  if max i j=n then h.testBit (min i j) else pair N t i j
def count (N : Nat) : Nat := if N=11 then 2 else 4
def order (N : Nat) (kind : Fin (count N)) : Nat :=
  if N=11 then (if kind.val=0 then 10 else 9) else
    match kind.val with | 1 => 11 | 2 => 10 | _ => 12
def mask (N : Nat) (kind : Fin (count N)) : Nat :=
  if N=11 then (if kind.val=0 then 158495020111019088292975255562 else 9444734656926049394710) else
    match kind.val with
    | 0 => 14855280693082744087392632874 | 1 => 4951760378943817067685560330
    | 2 => 604831853708092460023990 | _ => 40564825856395375891792278241302
def core (N : Nat) (kind : Fin (count N)) (i j : Fin (order N kind)) :=
  (mask N kind).testBit ((min i j).val*N+(max i j).val)

def label (n code i : Nat) : Fin (n+1) := Fin.ofNat (n+1) ((code >>> (4*i)) %16)
def weight (n h : Nat) := (Finset.univ.filter (fun i : Fin n => h.testBit i.val)).card

theorem pair_symm (N t i j) : pair N t i j = pair N t j i := by simp [pair,min_comm i j,max_comm i j,(eq_comm : i=j ↔ j=i)]
theorem aug_symm (N n t h i j) : augment N n t h i j = augment N n t h j i := by
  simp only [augment, min_comm i j, max_comm i j,pair_symm N t i j,(eq_comm : i=j ↔ j=i)]

abbrev Shape := Nat × Nat
def augmentedDegree (N n t h i : Nat) :=
  (Finset.univ.filter (fun j : Fin (n+1) => augment N n t h i j.val)).card
def growth (r d : Nat) := r*d+r*(r+1)/2

/-- The semantic interface to any certificate for one representative. -/
def row (N k : Nat) (s : Shape) (next : Shape → Prop) : Prop :=
  ∀ h : Fin (2^k), threshold N (k+1) ≤ s.2+weight k h.val → s.2+weight k h.val ≤ upper N →
    (∀ j : Fin k, weight k h.val ≤ augmentedDegree N k s.1 h.val j.val) →
    upper N ≤ s.2+weight k h.val+growth (N-(k+1)) (weight k h.val) →
    (∃ kind : Fin (count N), ∃ f : Fin (order N kind) ↪ Fin (k+1),
      ∀ i j, core N kind i j=true → augment N k s.1 h.val (f i).val (f j).val=true) ∨
    (∃ t : Nat, next (t,s.2+weight k h.val) ∧ ∃ e : Equiv.Perm (Fin (k+1)),
      ∀ i j, pair N t i.val j.val = augment N k s.1 h.val (e i).val (e j).val)

theorem dropBound (N : Nat) (ok : N=11 ∨ N=12) : ∀ n : Fin N, ∀ m d : Fin (upper N+1),
    threshold N (n.val+1) ≤ m.val → (n.val+1)*d.val ≤ 2*m.val → threshold N n.val ≤ m.val-d.val := by
  rcases ok with rfl | rfl <;> decide +kernel

theorem encode (f : Nat → Bool) (n : Nat) :
    ∃ h < 2^n, ∀ i<n, h.testBit i = f i := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,bits⟩ := ih
    have hi : x.testBit n=false := Nat.testBit_lt_two_pow hx
    cases hf : f n with
    | false =>
      refine ⟨x,by rw [Nat.pow_succ]; omega,?_⟩
      intro i h
      by_cases he : i=n
      · simpa [he,hf] using hi
      · exact bits _ (by omega)
    | true =>
      refine ⟨2^n+x,by rw [Nat.pow_succ]; omega,?_⟩
      intro i h
      by_cases he : i=n
      · subst i; simp [Nat.testBit_two_pow_add_eq,hi,hf]
      · rw [Nat.testBit_two_pow_add_gt (by omega)]
        exact bits i (by omega)
end Astra1182.Large

/- Soundness of a one-vertex extension in the forbidden-graph classification. -/
namespace Astra1182.Large
open SimpleGraph

def HasCore (N : Nat) {X : Type} (G : SimpleGraph X) : Prop :=
  ∃ kind : Fin (count N), ∃ e : Fin (order N kind) ↪ X, ∀ i j, core N kind i j=true → G.Adj (e i) (e j)
def Represents (N : Nat) {X : Type} (G : SimpleGraph X) (n mask : Nat) : Prop :=
  ∃ e : Fin n ≃ X, ∀ i j, G.Adj (e i) (e j) ↔ pair N mask i.val j.val=true
def Classified (N : Nat) {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (n : Nat) (shapes : Shape → Prop) :=
  HasCore N G ∨ ∃ s, shapes s ∧ G.edgeFinset.card=s.2 ∧ Represents N G n s.1

theorem aug_old {N n t h i j} (hi : i<n) (hj : j<n) : augment N n t h i j = pair N t i j := by
  by_cases he : i=j
  · simp [augment,pair,he]
  · simp [augment,he,(max_lt hi hj).ne]
theorem aug_last {N n t h i} (hi : i<n) : augment N n t h n i = h.testBit i := by
  simp [augment,Nat.ne_of_gt hi,max_eq_left hi.le,min_eq_right hi.le]

theorem extendStage {N : Nat} {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (v : X) (minimal : ∀ x, G.degree v ≤ G.degree x) {n : Nat} (cardX : Fintype.card X=n+1) (s : Shape) (next : Shape → Prop)
    (bound : threshold N (n+1) ≤ G.edgeFinset.card) (ceiling : G.edgeFinset.card ≤ upper N)
    (reach : upper N ≤ G.edgeFinset.card+growth (N-(n+1)) (G.degree v))
    (previous : (G.induce {v}ᶜ).edgeFinset.card=s.2) (rep : Represents N (G.induce {v}ᶜ) n s.1)
    (records : row N n s next) : Classified N G (n+1) next := by
  classical
  obtain ⟨e,old⟩ := rep
  let lab : Fin (n+1) → X := Fin.lastCases v (fun i => (e i).val)
  have labLast : lab (Fin.last n)=v := by simp [lab]
  have labCast (i : Fin n) : lab i.castSucc=(e i).val := by simp [lab]
  have inj : Function.Injective lab := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · intro hv; rw [labLast,labCast] at hv; exact ((e b).property (Set.mem_singleton_iff.mpr hv.symm)).elim
    · intro hv; rw [labCast,labLast] at hv; exact ((e a).property (Set.mem_singleton_iff.mpr hv)).elim
    · intro he; rw [labCast,labCast] at he; exact congrArg Fin.castSucc (e.injective (Subtype.ext he))
  let E := Equiv.ofBijective lab
    ((Fintype.bijective_iff_injective_and_card lab).mpr ⟨inj,by simp [cardX]⟩)
  have eLast : E (Fin.last n)=v := labLast
  have eCast (i : Fin n) : E i.castSucc=(e i).val := labCast i
  let f (k : Nat) := if hk : k<n then decide (G.Adj (e ⟨k,hk⟩).val v) else false
  obtain ⟨hood, hlow, masked⟩ := encode f n
  have bits (i : Fin n) : hood.testBit i.val=decide (G.Adj (e i).val v) := by
    simpa [f,i.isLt] using masked i.val i.isLt
  have extAdj (i j : Fin (n+1)) :
      G.Adj (E i) (E j) ↔ augment N n s.1 hood i.val j.val=true := by
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    all_goals simp only [eLast,eCast,Fin.val_last,Fin.val_castSucc]
    · simp [augment]
    · rw [aug_last b.isLt,bits,decide_eq_true_eq,G.adj_comm]
    · rw [aug_symm,aug_last a.isLt,bits,decide_eq_true_eq]
    · rw [aug_old a.isLt b.isLt]
      exact old a b
  let guest : Fin n ↪ X := e.toEmbedding.trans (Function.Embedding.subtype _)
  let set := Finset.univ.filter (fun i : Fin n => hood.testBit i.val)
  have mapped : set.map guest = G.neighborFinset v := by
    ext x
    constructor
    · intro hit
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hit
      apply (G.mem_neighborFinset v _).mpr
      exact (of_decide_eq_true ((bits i).symm.trans (Finset.mem_filter.mp hi).2)).symm
    · intro hit
      have hx := (G.mem_neighborFinset v _).mp hit
      let y : ↥({v}ᶜ : Set X) := ⟨x,hx.ne.symm⟩
      refine Finset.mem_map.mpr ⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rw [bits,decide_eq_true_eq,e.apply_symm_apply]; exact hx.symm
      · change (e (e.symm y)).val=x; rw [e.apply_symm_apply]
  have deg : G.degree v = weight n hood := by
    rw [←G.card_neighborFinset_eq_degree, ←mapped, Finset.card_map]
    rfl
  have count : G.edgeFinset.card=s.2+weight n hood := by
    rw [G.card_edgeFinset_induce_compl_singleton,G.card_edgeFinset_deleteIncidenceSet] at previous
    have hd := G.degree_le_card_edgeFinset v
    omega
  have augDegree (i : Fin (n+1)) : augmentedDegree N n s.1 hood i.val = G.degree (E i) := by
    rw [← G.card_neighborFinset_eq_degree (E i)]
    unfold augmentedDegree
    rw [← Finset.card_map E.toEmbedding]
    congr 1
    ext x
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact (G.mem_neighborFinset _ _).2 ((extAdj i j).2 (Finset.mem_filter.mp hj).2)
    · intro h
      refine Finset.mem_map.mpr ⟨E.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · apply (extAdj i _).1
        simpa using (G.mem_neighborFinset _ _).1 h
      · exact E.apply_symm_apply _
  have mind (j : Fin n) : weight n hood ≤ augmentedDegree N n s.1 hood j.val := by
    rw [←deg,show augmentedDegree N n s.1 hood j.val = G.degree (E j.castSucc) from augDegree j.castSucc]
    exact minimal _
  rcases records ⟨hood,hlow⟩ (count ▸ bound) (count ▸ ceiling) mind
      (by rw [←count,←deg]; exact reach) with ⟨kind,f,hf⟩ | ⟨t,ht,π,hπ⟩
  · exact Or.inl ⟨kind,f.trans E.toEmbedding,fun i j hit => (extAdj _ _).2 (hf i j hit)⟩
  · refine Or.inr ⟨(t,s.2+weight n hood),ht,count,π.trans E,?_⟩
    intro i j
    change G.Adj (E (π i)) (E (π j)) ↔ pair N t i.val j.val=true
    rw [extAdj,hπ i j]
end Astra1182.Large

/- Delete a vertex of minimum degree, classify the induced graph, and reattach the vertex. -/
namespace Astra1182.Large
open SimpleGraph

theorem growth_succ (r d : Nat) : growth (r+1) d = (d+1)+growth r (d+1) := by
  unfold growth
  have hm : (r+1)*(r+1+1) = r*(r+1)+2*(r+1) := by ring
  rw [hm, Nat.succ_mul r d, Nat.mul_succ r d]
  omega

theorem growth_mono {x y : Nat} (h : x ≤ y) (r : Nat) : growth r x ≤ growth r y :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem degree_before_delete {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (v : X) (x : ↥({v}ᶜ : Set X)) :
    G.degree x.val ≤ (G.induce {v}ᶜ).degree x+1 := by
  classical
  have sub : G.neighborFinset x.val ⊆ insert v (((G.induce {v}ᶜ).neighborFinset x).map (.subtype _)) := by
    rw [map_neighborFinset_induce]
    intro y hy
    by_cases hv : y=v
    · simp [hv]
    · exact Finset.mem_insert_of_mem <| Finset.mem_inter.mpr ⟨hy,by simpa using hv⟩
  have h := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  simpa using h

theorem classify (N : Nat) (ok : N=11 ∨ N=12) (stages : Nat → Shape → Prop) (base : stages 1 (0,0))
    (rows : ∀ n : Fin N, 0<n.val → ∀ s, stages n.val s → row N n.val s (stages (n.val+1))) :
    ∀ k < N, ∀ (X : Type) [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj],
      Fintype.card X=k+1 → threshold N (k+1) ≤ G.edgeFinset.card → G.edgeFinset.card ≤ upper N →
      upper N ≤ G.edgeFinset.card+growth (N-(k+1)) G.minDegree →
      Classified N G (k+1) (stages (k+1)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ X _ _ G _ hc _ _ _
    let e := (Fintype.equivFinOfCardEq hc).symm
    have size := G.card_edgeFinset_le_card_choose_two
    rw [hc] at size
    refine Or.inr ⟨(0,0),base,by exact Nat.eq_zero_of_le_zero size,e,?_⟩
    intro i j
    have he : i=j := Fin.ext (by omega)
    subst j
    simp [pair]
  | succ k ih =>
    intro hk X _ _ G _ hc lower ceiling reach
    have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,smallest⟩ := G.exists_minimal_degree_vertex
    have degSum : (k+2)*G.degree v ≤ 2*G.edgeFinset.card := calc
      _ = ∑ _ : X, G.degree v := by simp [hc]
      _ ≤ ∑ i, G.degree i := Finset.sum_le_sum fun i _ => by rw [←smallest]; exact G.minDegree_le_degree i
      _ = _ := G.sum_degrees_eq_twice_card_edges
    let n : Fin N := ⟨k+1,by omega⟩
    let m : Fin (upper N+1) := ⟨G.edgeFinset.card,by omega⟩
    let d : Fin (upper N+1) := ⟨G.degree v, lt_of_le_of_lt (G.degree_le_card_edgeFinset v) m.isLt⟩
    have residual := dropBound N ok n m d lower degSum
    have count := (G.card_edgeFinset_induce_compl_singleton v).trans (G.card_edgeFinset_deleteIncidenceSet v)
    have c : Fintype.card ↥({v}ᶜ : Set X) = k+1 := calc
      _ = Fintype.card X - Fintype.card ↥({v} : Set X) := Fintype.card_compl_set _
      _ = k+1 := by simp [hc]
    have ord : threshold N (k+1) ≤ (G.induce {v}ᶜ).edgeFinset.card := by rw [count]; exact residual
    have up : (G.induce {v}ᶜ).edgeFinset.card ≤ upper N := by rw [count]; omega
    have : Nonempty ↥({v}ᶜ : Set X) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y,delMin⟩ := (G.induce {v}ᶜ).exists_minimal_degree_vertex
    have delta : G.degree v ≤ (G.induce {v}ᶜ).minDegree+1 := by
      rw [delMin,←smallest]
      exact (G.minDegree_le_degree y.val).trans (degree_before_delete G v y)
    have delReach : upper N ≤ (G.induce {v}ᶜ).edgeFinset.card +
        growth (N-(k+1)) (G.induce {v}ᶜ).minDegree := by
      have add := G.degree_le_card_edgeFinset v
      rw [count,show N-(k+1)=N-(k+2)+1 by omega,growth_succ]
      have mono := growth_mono delta (N-(k+2))
      change upper N ≤ G.edgeFinset.card + growth (N-(k+2)) G.minDegree at reach
      rw [smallest] at reach
      omega
    rcases ih (by omega) _ (G.induce {v}ᶜ) c ord up delReach with ⟨kind,e,he⟩ | ⟨s,hs,sz,rep⟩
    · exact Or.inl ⟨kind,e.trans (Function.Embedding.subtype _),he⟩
    · exact extendStage G v (fun x => smallest ▸ G.minDegree_le_degree x) hc s _ lower ceiling (smallest ▸ reach) sz rep (rows n (by dsimp [n]; omega) s hs)
end Astra1182.Large

/- Recover the official embedding from a forbidden core, or use a cut to rule out a final class. -/
namespace Astra1182.Large
open SimpleGraph

theorem order_le {N : Nat} (valid : N=11 ∨ N=12) (kind : Fin (count N)) : order N kind ≤ N := by
  rcases valid with rfl | rfl <;> revert kind <;> decide

def incl {N : Nat} (valid : N=11 ∨ N=12) (kind : Fin (count N)) := Fin.castLEEmb (order_le valid kind)
def target (N : Nat) (kind : Fin (count N)) (u v : Fin N) :=
  (mask N kind).testBit ((min u v).val*N+(max u v).val)

theorem active {N : Nat} (valid : N=11 ∨ N=12) :
    ∀ kind : Fin (count N), ∀ u v : Fin N, target N kind u v=true →
    ∃ i j : Fin (order N kind), incl valid kind i=u ∧ incl valid kind j=v ∧ core N kind i j=true := by
  rcases valid with rfl | rfl <;> decide +kernel

def finalCuts (N : Nat) (last : Shape → Prop) : Prop :=
  ∀ s, last s → ∃ c : Nat, ∃ x y : Fin N, c.testBit x.val ≠ c.testBit y.val ∧
    ∀ i j : Fin N, c.testBit i.val ≠ c.testBit j.val → pair N s.1 i.val j.val=true

def lastEleven : List Nat := [24056546462113487,1099511098383,528900119576575,549489475583,1099245027327,4294967295,12817793023,8522825727]
theorem elevenCuts (last : Shape → Prop) (h : ∀ s, last s → s.1 ∈ lastEleven) : finalCuts 11 last := by
  have known : ∀ t ∈ lastEleven, ∃ c ∈ ([611,12,1] : List Nat),
      ∃ x y : Fin 11, c.testBit x.val ≠ c.testBit y.val ∧
      ∀ i j : Fin 11, c.testBit i.val ≠ c.testBit j.val → pair 11 t i.val j.val=true := by decide +kernel
  intro s hs
  obtain ⟨c,_,hc⟩ := known _ (h _ hs)
  exact ⟨c,hc⟩

theorem twelveCuts (last : Shape → Prop) (h : ∀ s, ¬last s) : finalCuts 12 last :=
  fun s hs => (h s hs).elim

theorem finish (N : Nat) (valid : N=11 ∨ N=12) (stages : Nat → Shape → Prop)
    (base : stages 1 (0,0))
    (rows : ∀ n : Fin N, 0<n.val → ∀ s, stages n.val s → row N n.val s (stages (n.val+1)))
    (cuts : finalCuts N (stages N))
    (G : SimpleGraph (Fin N)) (conn : G.Connected) (size : G.edgeSet.ncard=23) :
    ∃ kind : Fin (count N), ∃ e : Fin N ↪ Fin N, ∀ i j, G.Adj i j → target N kind (e i) (e j)=false := by
  classical
  have countG : G.edgeFinset.card=23 := by
    rwa [←show G.edgeSet.ncard=G.edgeFinset.card from Set.ncard_eq_toFinset_card' _]
  have csize : Gᶜ.edgeFinset.card=upper N := by
    have sets : Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin N)).edgeFinset \ G.edgeFinset := by
      apply Finset.coe_injective
      simp only [Finset.coe_sdiff,coe_edgeFinset,←edgeSet_sdiff,top_sdiff]
    rw [sets,Finset.card_sdiff_of_subset (edgeFinset_mono le_top),
      card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,countG]
    rcases valid with rfl | rfl <;> decide
  have hn : N-1+1=N := by omega
  have run := classify N valid stages base rows (N-1) (by omega) (Fin N) Gᶜ
  rw [hn] at run
  have low : threshold N N ≤ upper N := by rcases valid with rfl | rfl <;> decide
  obtain hc | ⟨s,hs,_,e,rel⟩ := run (by simp) (csize ▸ low) csize.le (by simp [csize,growth])
  · obtain ⟨kind,f,hf⟩ := hc
    obtain ⟨π,map⟩ := Equiv.Perm.exists_extending_pair (incl valid kind) f (incl valid kind).injective f.injective
    refine ⟨kind,π.symm.toEmbedding,?_⟩
    intro u v huv
    change target N kind (π.symm u) (π.symm v)=false
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨i,j,ha,hb,hit⟩ := active valid kind _ _ bad
    have ui : f i=u := by rw [←map i,ha,π.apply_symm_apply]
    have vj : f j=v := by rw [←map j,hb,π.apply_symm_apply]
    exact (hf i j hit).2 (by simpa [ui,vj] using huv)
  · obtain ⟨cut,a,b,apart,cross⟩ := cuts s hs
    let tag (x : Fin N) := cut.testBit (e.symm x).val
    have same {x y} (xy : G.Adj x y) : tag x=tag y := by
      by_contra hn
      have h := (rel (e.symm x) (e.symm y)).2 (cross _ _ hn)
      exact h.2 (by simpa using xy)
    have along {x y : Fin N} (p : G.Walk x y) : tag x=tag y := by
      induction p with
      | nil => rfl
      | cons h _ ih => exact (same h).trans ih
    exact (apart (by simpa [tag] using along (conn.preconnected (e a) (e b)).some)).elim

end Astra1182.Large

namespace Astra1182.Large
structure Certificate (N : Nat) where
  stages : Nat → Shape → Prop
  base : stages 1 (0,0)
  rows : ∀ n : Fin N, 0<n.val → ∀ s, stages n.val s → row N n.val s (stages (n.val+1))
  cuts : finalCuts N (stages N)

theorem complete (cert : Certificate 11) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H1_R1.H2 := by
  intro G conn size
  obtain ⟨kind,e,valid⟩ := finish 11 (Or.inl rfl) cert.stages cert.base cert.rows cert.cuts G conn size
  have mem : ∀ k, mask 11 k ∈ [158495020111019088292975255562,9444734656926049394710] := by decide
  exact ⟨mask 11 kind,mem kind,e,valid⟩
end Astra1182.Large


/- Reflection for the finite extension records of the 11- and 12-vertex classifications. -/
namespace Astra1182.Large.Reflect
open Astra1182.Large

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n

theorem every_at {f : Nat → Bool} {n : Nat} (h : every f n = true) {i : Nat} (hi : i<n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i=n
    · simpa [e] using right
    · exact ih left (by omega)

def unionBits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => unionBits f n ||| f n

theorem mem_union (f : Nat → Nat) (n h : Nat) :
    (unionBits f n).testBit h = true ↔ ∃ i<n, (f i).testBit h = true := by
  induction n with
  | zero => simp [unionBits]
  | succ n ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i,hi,v⟩ | v)
      · exact ⟨i,by omega,v⟩
      · exact ⟨n,by omega,v⟩
    · rintro ⟨i,hi,hit⟩
      by_cases e : i=n
      · exact Or.inr (e ▸ hit)
      · exact Or.inl ⟨i,by omega,hit⟩

def cone (col : Nat → Nat) (full r : Nat) : Nat → Nat
  | 0 => full
  | j+1 => if r.testBit j then cone col full r j &&& col j else cone col full r j

theorem mem_cone (col : Nat → Nat) (full r k h : Nat) :
    (cone col full r k).testBit h = true ↔
      full.testBit h = true ∧ ∀ i<k, r.testBit i = true → (col i).testBit h = true := by
  induction k with
  | zero => simp [cone]
  | succ k ih =>
    by_cases bit : r.testBit k = true
    · rw [cone, if_pos bit, Nat.testBit_and, Bool.and_eq_true_iff, ih]
      constructor
      · rintro ⟨⟨top,lower⟩,endbit⟩
        refine ⟨top,fun i hi hr => ?_⟩
        by_cases e : i=k
        · simpa [e] using endbit
        · exact lower i (by omega) hr
      · rintro ⟨top,all⟩
        exact ⟨⟨top,fun i hi => all i (by omega)⟩,all k (by omega) bit⟩
    · rw [cone, if_neg bit, ih]
      constructor
      · rintro ⟨top,lower⟩
        refine ⟨top,fun i hi hr => ?_⟩
        have ne : i ≠ k := by intro eq; exact bit (eq ▸ hr)
        exact lower i (by omega) hr
      · rintro ⟨top,all⟩
        exact ⟨top,fun i hi => all i (by omega)⟩

def numTrue (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => numTrue f n + if f n then 1 else 0

theorem numTrue_eq (f : Nat → Bool) (n : Nat) :
    numTrue f n = (Finset.univ.filter (fun i : Fin n => f i.val)).card := by
  have sum (m : Nat) : numTrue f m = ∑ i : Fin m, if f i.val then (1 : Nat) else 0 := by
    induction m with
    | zero => simp [numTrue]
    | succ m ih => rw [numTrue, Fin.sum_univ_castSucc, ih]; rfl
  simpa only [Finset.sum_boole, Nat.cast_id] using sum n

def oldDegree (N k t i : Nat) := literal t fun t => literal i fun i => numTrue (pair N t i) k

theorem aug_degree (N k t h : Nat) (i : Fin k) :
    augmentedDegree N k t h i.val = oldDegree N k t i.val + if h.testBit i.val then 1 else 0 := by
  simp only [augmentedDegree,oldDegree,literal_eq]
  rw [← numTrue_eq, numTrue]
  have old : ∀ j<k, augment N k t h i.val j = pair N t i.val j := by
    intro j hj
    have lt : max i.val j < k := max_lt i.isLt hj
    by_cases e : i.val = j <;> simp [augment, pair, e, lt.ne]
  have eq {n : Nat} (hn : n≤k) :
      numTrue (augment N k t h i.val) n = numTrue (pair N t i.val) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [numTrue, numTrue, ih (by omega), old n (by omega)]
  rw [eq (le_refl _)]
  simp [augment, i.isLt.ne]

def subsetBits (a b : Nat) := a &&& b == a

theorem subset_at {a b : Nat} (incl : subsetBits a b = true) {j : Nat} (hit : a.testBit j=true) :
    b.testBit j=true := by
  have t := congrArg (fun z : Nat => z.testBit j) (beq_iff_eq.mp incl)
  simpa [Nat.testBit_and,hit] using t

structure Coordinates (k : Nat) where
  col : Nat → Nat
  size : Nat → Nat
  col_eq : ∀ (h : Fin (2^k)) (i : Fin k), (col i.val).testBit h.val = h.val.testBit i.val
  size_eq : ∀ (h : Fin (2^k)), (size (weight k h.val)).testBit h.val = true

def full (k : Nat) := 2^(2^k)-1

def candidates (N k edges md lows : Nat) (coord : Coordinates k) :=
  unionBits (fun d =>
    if threshold N (k+1) ≤ edges+d ∧ edges+d ≤ upper N ∧
        upper N ≤ edges+d+growth (N-(k+1)) d then
      if d ≤ md then coord.size d else if d=md+1 then coord.size d &&& cone coord.col (full k) lows k else 0
    else 0) (k+1)

def minOK (N k t md vertex lows : Nat) :=
  decide (vertex<k) && (oldDegree N k t vertex == md) &&
    every (fun i => !lows.testBit i || oldDegree N k t i == md) k

theorem candidate_hit {N k t edges md vertex lows : Nat} {coord : Coordinates k}
    (ok : minOK N k t md vertex lows = true) (h : Fin (2^k))
    (lower : threshold N (k+1) ≤ edges+weight k h.val) (upperE : edges+weight k h.val ≤ upper N)
    (mins : ∀ j : Fin k, weight k h.val ≤ augmentedDegree N k t h.val j.val)
    (bound : upper N ≤ edges+weight k h.val+growth (N-(k+1)) (weight k h.val)) :
    (candidates N k edges md lows coord).testBit h.val=true := by
  obtain ⟨vcheck,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨vlt,vdeg⟩ := Bool.and_eq_true_iff.mp vcheck
  let v : Fin k := ⟨vertex,of_decide_eq_true vlt⟩
  let d := weight k h.val
  have hk : d≤k := by
    have z := Finset.card_filter_le Finset.univ (fun i : Fin k => h.val.testBit i.val = true)
    simpa [d,weight] using z
  apply (mem_union _ _ _).mpr
  refine ⟨d,by omega,?_⟩
  rw [if_pos ⟨lower,upperE,bound⟩]
  by_cases sm : d ≤ md
  · simp only [if_pos sm]; exact coord.size_eq h
  · have vm := mins v
    rw [aug_degree] at vm
    change d ≤ oldDegree N k t vertex + _ at vm
    rw [beq_iff_eq.mp vdeg] at vm
    have last : d=md+1 := by split at vm <;> omega
    rw [if_neg sm, if_pos last, Nat.testBit_and, Bool.and_eq_true_iff]
    refine ⟨coord.size_eq h,(mem_cone _ _ _ _ _).mpr ⟨?_,?_⟩⟩
    · simp [full,h.isLt]
    · intro i hi bi
      have ti : oldDegree N k t i=md := by
        have := every_at rest hi
        simpa [bi] using this
      have tmin := mins ⟨i,hi⟩
      rw [aug_degree] at tmin
      change d ≤ oldDegree N k t i + (if h.val.testBit i then 1 else 0) at tmin
      rw [ti] at tmin
      rw [coord.col_eq h ⟨i,hi⟩]
      split at tmin <;> simp_all <;> omega

def coordOK (k : Nat) (col size : Nat → Nat) :=
  every (fun h => every (fun i => (col i).testBit h == h.testBit i) k &&
    (size (numTrue h.testBit k)).testBit h) (2^k)

def coordinates (k : Nat) (col size : Nat → Nat) (ok : coordOK k col size = true) : Coordinates k where
  col := col
  size := size
  col_eq h i := by
    have hit := (Bool.and_eq_true_iff.mp (every_at ok h.isLt)).1
    exact beq_iff_eq.mp (every_at hit i.isLt)
  size_eq h := by
    have hit := (Bool.and_eq_true_iff.mp (every_at ok h.isLt)).2
    simpa only [numTrue_eq, weight] using hit

def listBits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x ||| listBits f xs

theorem mem_listBits {α : Type} (f : α → Nat) (xs : List α) (h : Nat) :
    (listBits f xs).testBit h = true ↔ ∃ x ∈ xs, (f x).testBit h = true := by
  induction xs with
  | nil => simp [listBits]
  | cons x xs ih => simp [listBits, Nat.testBit_or, ih]

end Astra1182.Large.Reflect

/- Reflect short injection codes, forbidden-core embeddings and graph isomorphisms. -/
namespace Astra1182.Large.Rules
open Astra1182.Large

def digit (code i : Nat) := (code >>> (4*i)) % 16

def scan (k code : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | r+1, used =>
    let x := digit code r
    decide (x≤k) && !used.testBit x && scan k code r (used ||| 2^x)

theorem scan_sound {k code r used} (ok : scan k code r used=true) :
    (∀ i<r, digit code i ≤ k ∧ used.testBit (digit code i)=false) ∧
    (∀ i<r, ∀ j<r, digit code i=digit code j → i=j) := by
  induction r generalizing used with
  | zero => simp
  | succ r ih =>
    simp only [scan,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨bound,clear⟩,small⟩ := ok
    have lim : digit code r ≤ k := of_decide_eq_true bound
    have free : used.testBit (digit code r)=false := by simpa using clear
    obtain ⟨fresh,unique⟩ := ih small
    have prior (i : Nat) (hi : i<r) : used.testBit (digit code i)=false ∧ digit code i ≠ digit code r := by
      have hh := (fresh i hi).2
      rw [Nat.testBit_or] at hh
      obtain ⟨hu,hp⟩ := Bool.or_eq_false_iff.mp hh
      exact ⟨hu,fun e => by simp [e,Nat.testBit_two_pow_self] at hp⟩
    constructor
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact ⟨(fresh i h).1,(prior i h).1⟩
      · exact ⟨lim,free⟩
    · intro i hi j hj e
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | rfl
      · exact unique i h j h' e
      · exact ((prior i h).2 e).elim
      · exact ((prior j h').2 e.symm).elim
      · rfl

def image {k code r} (ok : scan k code r 0=true) : Fin r ↪ Fin (k+1) where
  toFun i := ⟨digit code i.val, Nat.lt_succ_of_le ((scan_sound ok).1 i.val i.isLt).1⟩
  inj' i j h := Fin.ext ((scan_sound ok).2 i.val i.isLt j.val j.isLt (congrArg Fin.val h))

def positive : Nat → Nat → List (Nat × Nat)
  | 11, 0 => [(0,1),(1,2),(0,3),(2,3),(1,4),(3,4),(4,5),(5,6),(1,7),(3,7),(6,7),(5,8),(7,8),(8,9)]
  | 11, 1 => [(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(3,4),(2,5),(4,5),(2,6),(4,6),(1,7),(6,7),(3,8)]
  | 12, 0 => [(0,1),(1,2),(0,3),(2,3),(1,4),(3,4),(0,5),(2,5),(4,5),(3,6),(5,6),(3,7),(5,7),(7,8),(7,9),(4,10),(2,11)]
  | 12, 1 => [(0,1),(1,2),(0,3),(2,3),(1,4),(3,4),(2,5),(4,5),(3,6),(5,6),(3,7),(5,7),(7,8),(2,9),(4,9),(2,10),(4,10)]
  | 12, 2 => [(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(3,4),(0,5),(3,5),(4,5),(2,6),(5,6),(0,7),(3,7),(6,7),(1,8),(5,8),(2,9)]
  | 12, 3 => [(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(2,4),(3,4),(1,5),(4,5),(1,6),(4,6),(2,7),(6,7),(6,8),(8,9),(6,10),(3,11)]
  | _, _ => []

theorem positive_complete (N : Nat) (valid : N=11 ∨ N=12) :
    ∀ k : Fin (count N), ∀ i j : Fin (order N k), core N k i j=true →
      (i.val,j.val)∈positive N k.val ∨ (j.val,i.val)∈positive N k.val := by
  rcases valid with rfl | rfl <;> decide +kernel

def copyOK (N k kind code old req : Nat) : Bool :=
  literal code fun code => literal old fun old => literal req fun req =>
  if hk : kind < count N then
    decide (N=11 ∨ N=12) && scan k code (order N ⟨kind,hk⟩) 0 &&
      (positive N kind).all (fun p => augment N k old req (digit code p.1) (digit code p.2))
  else false

theorem aug_mono {N k old req t h i j : Nat} (oldSub : old &&& t=old)
    (hood : ∀ u<k, req.testBit u=true → h.testBit u=true) (hi : i≤k) (hj : j≤k)
    (hit : augment N k old req i j=true) : augment N k t h i j=true := by
  by_cases same : i=j
  · simp [augment,same] at hit
  by_cases last : max i j=k
  · have small : min i j<k := by omega
    simpa [augment,same,last] using hood _ small (by simpa [augment,same,last] using hit)
  · let q := (min i j)*(2*N-1-min i j)/2 + max i j-min i j-1
    have b : old.testBit q=true := by simpa [q,augment,same,last,pair] using hit
    have eb := congrArg (fun x : Nat => x.testBit q) oldSub
    have m : t.testBit q=true := by simpa [Nat.testBit_and,b] using eb
    simpa [q,augment,same,last,pair] using m

theorem copy_sound {N k kind code old req t h} (ok : copyOK N k kind code old req = true)
    (sub : old &&& t=old) (hood : ∀ i<k, req.testBit i=true → h.testBit i=true) :
    ∃ kind : Fin (count N), ∃ f : Fin (order N kind) ↪ Fin (k+1),
      ∀ i j, core N kind i j=true → augment N k t h (f i).val (f j).val=true := by
  simp only [copyOK,literal_eq] at ok
  split at ok
  next hk =>
    simp only [Bool.and_eq_true_iff] at ok
    obtain ⟨⟨guard,scanOK⟩,pairs⟩ := ok
    let kind' : Fin (count N) := ⟨kind,hk⟩
    let f := image scanOK
    refine ⟨kind',f,?_⟩
    intro i j hit
    apply aug_mono sub hood (Nat.le_of_lt_succ (f i).isLt) (Nat.le_of_lt_succ (f j).isLt)
    rcases positive_complete N (of_decide_eq_true guard) kind' i j hit with hi | hj
    · exact List.all_eq_true.mp pairs _ hi
    · rw [aug_symm]; exact List.all_eq_true.mp pairs _ hj
  next => contradiction

def allLt (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allLt f n

theorem allLt_sound {f n} (ok : allLt f n=true) : ∀ i<n, f i=true := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨last,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact ih rest i h
    · exact last

def isoOK (N k t h child code : Nat) : Bool :=
  literal t fun t => literal h fun h => literal child fun child => literal code fun code =>
  scan k code (k+1) 0 && allLt (fun j => allLt (fun i =>
    pair N child i j == augment N k t h (digit code i) (digit code j)) j) (k+1)

theorem iso_sound {N k t h child code} (ok : isoOK N k t h child code=true) :
    ∃ e : Equiv.Perm (Fin (k+1)), ∀ i j,
      pair N child i.val j.val = augment N k t h (e i).val (e j).val := by
  simp only [isoOK,literal_eq] at ok
  obtain ⟨checked,pairs⟩ := Bool.and_eq_true_iff.mp ok
  let f := image checked
  let e := Equiv.ofBijective f f.injective.bijective_of_finite
  refine ⟨e,?_⟩
  intro i j
  have hpair (a b : Fin (k+1)) (ab : a.val<b.val) :
      pair N child a.val b.val = augment N k t h (e a).val (e b).val :=
    beq_iff_eq.mp (allLt_sound (allLt_sound pairs b.val b.isLt) a.val ab)
  rcases lt_trichotomy i.val j.val with before | same | after
  · exact hpair _ _ before
  · have eq : i=j := Fin.ext same
    simp [eq,pair,augment]
  · rw [pair_symm,aug_symm]; exact hpair _ _ after

end Astra1182.Large.Rules

namespace Astra1182.Large.Reflect
open Astra1182.Large Astra1182.Large.Rules

structure ShapeTable where
  length : Nat
  entry : Nat → Shape

def ShapeTable.contains (tab : ShapeTable) (s : Shape) : Prop := ∃ j<tab.length, tab.entry j = s

structure CopyEntry where
  kind : Nat
  code : Nat
  old : Nat
  req : Nat

structure IsoEntry where
  hood : Nat
  child : Nat
  code : Nat

structure Hints where
  vertex : Nat
  lows : Nat
  copies : List Nat
  isos : List IsoEntry

structure Layer where
  entries : Nat
  dict : Nat → CopyEntry
  hints : Nat → Hints

def dictOK (N k : Nat) (L : Layer) (i : Nat) : Bool :=
  let w := L.dict i
  copyOK N k w.kind w.code w.old w.req

def isoChecked (N k : Nat) (s : Shape) (children : ShapeTable) (z : IsoEntry) : Bool :=
  let t := children.entry z.child
  decide (z.child < children.length) && (t.2 == s.2 + numTrue z.hood.testBit k) &&
    isoOK N k s.1 z.hood t.1 z.code

def testRow (N k : Nat) (coord : Coordinates k) (L : Layer) (parents children : ShapeTable) (i : Nat) : Bool :=
  let s := parents.entry i
  literal s.1 fun t => literal s.2 fun edges =>
  let s : Shape := (t,edges)
  let a := L.hints i
  literal (oldDegree N k s.1 a.vertex) fun md =>
  let C := listBits (fun j => cone coord.col (full k) (L.dict j).req k) a.copies
  let I := listBits (fun z => 2^z.hood) a.isos
  minOK N k s.1 md a.vertex a.lows &&
    a.copies.all (fun j => decide (j<L.entries) && subsetBits (L.dict j).old s.1) &&
    a.isos.all (isoChecked N k s children) &&
    subsetBits (candidates N k s.2 md a.lows coord) (C ||| I)

theorem testRow_sound {N k : Nat} {coord : Coordinates k} {L : Layer} {parents children : ShapeTable}
    (checked : ∀ j<L.entries, dictOK N k L j = true) {i : Nat}
    (ok : testRow N k coord L parents children i = true) :
    row N k (parents.entry i) children.contains := by
  let s := parents.entry i
  let a := L.hints i
  let md := oldDegree N k s.1 a.vertex
  let C := listBits (fun j => cone coord.col (full k) (L.dict j).req k) a.copies
  let I := listBits (fun z => 2^z.hood) a.isos
  simp only [testRow,literal_eq] at ok
  obtain ⟨prev,cover⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨prev,isos⟩ := Bool.and_eq_true_iff.mp prev
  obtain ⟨minTest,copyTest⟩ := Bool.and_eq_true_iff.mp prev
  intro h hl hu hm hg
  have good := candidate_hit (coord:=coord) minTest h hl hu hm hg
  have existsRule : (C ||| I).testBit h.val=true := subset_at cover good
  rw [Nat.testBit_or, Bool.or_eq_true] at existsRule
  rcases existsRule with cbit | ibit
  · obtain ⟨j,hj,uses⟩ := (mem_listBits _ _ _).mp cbit
    have w := (List.all_eq_true.mp copyTest) j hj
    obtain ⟨valid,incl⟩ := Bool.and_eq_true_iff.mp w
    refine Or.inl (copy_sound (checked j (of_decide_eq_true valid)) (beq_iff_eq.mp incl) ?_)
    intro n hn hb
    have cg := ((mem_cone _ _ _ _ _).mp uses).2 n hn hb
    simpa only [coord.col_eq h ⟨n,hn⟩] using cg
  · obtain ⟨z,hz,hit⟩ := (mem_listBits _ _ _).mp ibit
    have eq : z.hood=h.val := by simpa only [Nat.testBit_two_pow,decide_eq_true_eq] using hit
    have wz := List.all_eq_true.mp isos z hz
    obtain ⟨base,per⟩ := Bool.and_eq_true_iff.mp wz
    obtain ⟨idx,size⟩ := Bool.and_eq_true_iff.mp base
    let t := children.entry z.child
    have sz : t.2 = s.2 + weight k h.val := by
      simpa only [eq,numTrue_eq,weight] using (beq_iff_eq.mp size)
    refine Or.inr ⟨t.1,⟨z.child,of_decide_eq_true idx,?_⟩,?_⟩
    · exact Prod.ext rfl sz
    · rw [← eq]
      exact iso_sound per

end Astra1182.Large.Reflect

/- Finite witnesses are stored in bit fields. Their decoding is untrusted input
to the row verifier: every permutation and every final cover is checked again. -/
namespace Astra1182.Large.Reflect
open Astra1182.Large Astra1182.Large.Rules

abbrev Pages := Nat → Nat

def getBits (pages : Pages) (offset width : Nat) : Nat :=
  let j := offset/4096
  let pos := offset%4096
  let first := pages j >>> pos
  (if pos+width≤4096 then first else first ||| (pages (j+1) <<< (4096-pos))) % (2^width)

def fields (g : Nat → Nat) (n : Nat) := (List.range n).map g

def emitEdge (N a b : Nat) := let i:=min a b; let j:=max a b; 2^(i*(2*N-1-i)/2+j-i-1)

def putHood (N k hood : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => putHood N k hood i ||| (if hood.testBit i then emitEdge N i k else 0)

structure ShapePages where
  length : Nat
  parentWidth : Nat
  pages : Pages

def shape (N : Nat) (config : Nat → ShapePages) : Nat → Nat → Shape
  | 0, _ => (0,0)
  | k+1, j =>
    let S := config (k+1)
    if N=12 ∧ k+1=8 ∨ N=11 ∧ k+1=7 then
      let offset := j*(S.parentWidth+6)
      (getBits S.pages offset S.parentWidth, getBits S.pages (offset+S.parentWidth) 6)
    else
      let offset := j*(k+S.parentWidth)
      let hood := getBits S.pages offset k
      let i := getBits S.pages (offset+k) S.parentWidth
      let p := shape N config k i
      (p.1 ||| putHood N k hood k, p.2 + numTrue hood.testBit k)

def stageTable (N : Nat) (config : Nat → ShapePages) (k : Nat) : ShapeTable :=
  ⟨(config k).length,shape N config k⟩

def unpackPerm : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | r+1, rank, available =>
    literal available fun available =>
    literal (4*(rank%(r+1))) fun offset =>
    let bit := 2^offset
    let rest := available >>> offset
    let digit := rest%16
    let next := (available%bit) ||| ((rest >>> 4) <<< offset)
    digit ||| (unpackPerm r (rank/(r+1)) next <<< 4)

def decodePerm (k rank : Nat) := unpackPerm (k+1) rank 0xfedcba9876543210

def imageEntry (N k kind code : Nat) : CopyEntry :=
  literal code fun code =>
  let v := (positive N kind).foldl (fun (m : Nat × Nat) e =>
    let a := digit code e.1
    let b := digit code e.2
    if max a b=k then (m.1,m.2 ||| 2^(min a b)) else (m.1 ||| emitEdge N a b,m.2)) (0,0)
  ⟨kind,code,v.1,v.2⟩

def invLast (k code : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if digit code j=k then j else invLast k code j

def isoHood (N k child code : Nat) : Nat :=
  literal child fun child => literal code fun code =>
  literal (invLast k code (k+1)) fun i =>
  unionBits (fun j => if pair N child i j then 2^(digit code j) else 0) (k+1)

structure Layout where
  dictLen : Nat
  copyWidth : Nat
  childWidth : Nat
  permWidth : Nat
  rankWidth : Nat
  kindWidth : Nat
  colsLenWidth : Nat
  isoLenWidth : Nat
  newWidth : Nat
  newBaseWidth : Nat
  offsetWidth : Nat
  headerStart : Nat
  groupStart : Nat
  copyStart : Nat
  permStart : Nat
  payload : Nat
  raw : Pages

def rowLengths (L : Layout) (i : Nat) :=
  let b := L.headerStart+i*(L.colsLenWidth+L.isoLenWidth+L.newWidth)
  (getBits L.raw b L.colsLenWidth, getBits L.raw (b+L.colsLenWidth) L.isoLenWidth)

def newCount (L : Layout) (i : Nat) :=
  getBits L.raw (L.headerStart+i*(L.colsLenWidth+L.isoLenWidth+L.newWidth)+L.colsLenWidth+L.isoLenWidth) L.newWidth

def prefixNew (L : Layout) (group : Nat) : Nat → Nat
  | 0 => getBits L.raw (L.groupStart+group*(L.offsetWidth+L.newBaseWidth)+L.offsetWidth) L.newBaseWidth
  | j+1 => prefixNew L group j + newCount L (group*16+j)

def identityCode : Nat → Nat
  | 0 => 0
  | j+1 => identityCode j ||| (j <<< (4*j))

def advanceRows (L : Layout) (group : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let len := rowLengths L (group*16+n)
           advanceRows L group n + len.1*L.copyWidth + len.2*(L.permWidth+L.childWidth)

def pickSmallest (N k t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => let old := pickSmallest N k t j
           if oldDegree N k t j < oldDegree N k t old then j else old

def makeLayer (N k : Nat) (parents children : ShapeTable) (L : Layout) : Layer where
  entries := L.dictLen
  dict j := let loc := L.copyStart+j*(L.rankWidth+L.kindWidth)
            let rank := getBits L.raw loc L.rankWidth
            let kind := getBits L.raw (loc+L.rankWidth) L.kindWidth
            imageEntry N k kind (decodePerm k rank)
  hints i :=
    let len := rowLengths L i
    let group := i/16
    let p := L.payload + getBits L.raw (L.groupStart + group*(L.offsetWidth+L.newBaseWidth)) L.offsetWidth +
      advanceRows L group (i%16)
    let c := fields (fun j => getBits L.raw (p+j*L.copyWidth) L.copyWidth) len.1
    let off := p+len.1*L.copyWidth
    let z := (List.range len.2).map (fun j =>
      let q := off+j*(L.childWidth+L.permWidth)
      let step := getBits L.raw q L.childWidth
      let pi := getBits L.raw (q+L.childWidth) L.permWidth
      let rank := getBits L.raw (L.permStart+pi*L.rankWidth) L.rankWidth
      let perm := decodePerm k rank
      let target := (children.entry step).1
      (⟨isoHood N k target perm, step, perm⟩ : IsoEntry))
    let fresh := if L.newWidth=0 then [] else
      let q := prefixNew L group (i%16)
      let identity := identityCode (k+1)
      fields (fun j => j) (newCount L i)
        |>.map (fun j => (⟨isoHood N k (children.entry (q+j)).1 identity,q+j,identity⟩ : IsoEntry))
    literal (parents.entry i).1 fun t =>
    literal (pickSmallest N k t k) fun v =>
    literal (oldDegree N k t v) fun md =>
    let lows := unionBits (fun j => if oldDegree N k t j = md then 2^j else 0) k
    ⟨v,lows,c,z++fresh⟩

end Astra1182.Large.Reflect

/- Coordinates of the neighborhood cube, interval checks, and construction of the two certificates. -/
namespace Astra1182.Large.Board
open Astra1182.Large Astra1182.Large.Reflect

/-- Truth tables on eleven bits. Smaller cubes occupy their low bits. -/
def column11 (i : Nat) :=
  if i<11 then
    let block := 2^(2^i)
    (full 11 / (block+1))*block
  else 0

def lowWeight11 : Nat → Nat
  | 0 => 0x1
  | 1 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000100010116
  | 2 => 0x1000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000001000101160000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000010001011600000000000000000000000000000001000000000000000100000001000101160000000000000001000000010001011600000001000101160001011601161668
  | 3 => 0x10000000000000000000000000000000100000000000000010000000100010116000000000000000000000000000000010000000000000001000000010001011600000000000000010000000100010116000000010001011600010116011616680000000000000000000000000000000100000000000000010000000100010116000000000000000100000001000101160000000100010116000101160116166800000000000000010000000100010116000000010001011600010116011616680000000100010116000101160116166800010116011616680116166816686880
  | 4 => 0x1000000000000000100000001000101160000000000000001000000010001011600000001000101160001011601161668000000000000000100000001000101160000000100010116000101160116166800000001000101160001011601161668000101160116166801161668166868800000000000000001000000010001011600000001000101160001011601161668000000010001011600010116011616680001011601161668011616681668688000000001000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000
  | 5 => 0x10000000100010116000000010001011600010116011616680000000100010116000101160116166800010116011616680116166816686880000000010001011600010116011616680001011601161668011616681668688000010116011616680116166816686880011616681668688016686880688080000000000100010116000101160116166800010116011616680116166816686880000101160116166801161668166868800116166816686880166868806880800000010116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000
  | 6 => 0x1000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000000101160116166801161668166868800116166816686880166868806880800001161668166868801668688068808000166868806880800068808000800000000001011601161668011616681668688001161668166868801668688068808000011616681668688016686880688080001668688068808000688080008000000001161668166868801668688068808000166868806880800068808000800000001668688068808000688080008000000068808000800000008000000000000000
  | 7 => 0x10116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000011616681668688016686880688080001668688068808000688080008000000016686880688080006880800080000000688080008000000080000000000000000116166816686880166868806880800016686880688080006880800080000000166868806880800068808000800000006880800080000000800000000000000016686880688080006880800080000000688080008000000080000000000000006880800080000000800000000000000080000000000000000000000000000000
  | 8 => 0x1161668166868801668688068808000166868806880800068808000800000001668688068808000688080008000000068808000800000008000000000000000166868806880800068808000800000006880800080000000800000000000000068808000800000008000000000000000800000000000000000000000000000001668688068808000688080008000000068808000800000008000000000000000688080008000000080000000000000008000000000000000000000000000000068808000800000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000
  | _ => 0


def flipColumns : Nat → Nat → Nat
  | 0, value => value
  | i+1, value =>
    let lower := flipColumns i value
    let mask := column11 i
    ((lower &&& mask) >>> (2^i)) ||| ((lower <<< (2^i)) &&& mask)

def weight11 (d : Nat) :=
  if d≤8 then lowWeight11 d else if d≤11 then flipColumns 11 (lowWeight11 (11-d)) else 0

def col (k i : Nat) := column11 i &&& full k
def size (k d : Nat) := weight11 d &&& full k

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
theorem coords_ok : ∀ k : Fin 12, coordOK k.val (col k.val) (size k.val)=true := by decide +kernel

def coords (k : Nat) (hk : k≤11) : Coordinates k :=
  coordinates k (col k) (size k) (coords_ok ⟨k,Nat.lt_succ_of_le hk⟩)

def slice (f : Nat → Bool) (lo len : Nat) : Bool := every (fun j => f (lo+j)) len

theorem slice_at {f lo len i} (ok : slice f lo len=true) (lower : lo ≤ i) (upper : i<lo+len) :
    f i=true := by
  have := every_at (f := fun j => f (lo+j)) ok (i := i-lo) (by omega)
  simpa only [Nat.add_sub_of_le lower] using this

theorem slice_of_all {f lo len} (ok : ∀ i, lo ≤ i → i<lo+len → f i=true) : slice f lo len=true := by
  induction len with
  | zero => rfl
  | succ len ih =>
    change (every (fun j => f (lo+j)) len && f (lo+len))=true
    exact Bool.and_eq_true_iff.mpr ⟨ih (fun i h₁ h₂ => ok i h₁ (by omega)),ok _ (by omega) (by omega)⟩

theorem slice_add {f lo a b} (first : slice f lo a=true) (second : slice f (lo+a) b=true) :
    slice f lo (a+b)=true := by
  apply slice_of_all
  intro i lower upper
  by_cases left : i<lo+a
  · exact slice_at first lower left
  · exact slice_at second (by omega) (by omega)

def layer (N : Nat) (S : Nat → ShapePages) (L : Nat → Layout) (k : Nat) :=
  makeLayer N k (stageTable N S k) (stageTable N S (k+1)) (L k)

def dictTest (N : Nat) (S : Nat → ShapePages) (L : Nat → Layout) (k i : Nat) :=
  dictOK N k (layer N S L k) i

def rowTest (N : Nat) (S : Nat → ShapePages) (L : Nat → Layout) (k : Nat) (hk : k≤11) (i : Nat) :=
  testRow N k (coords k hk) (layer N S L k) (stageTable N S k) (stageTable N S (k+1)) i

def baseTest (N : Nat) (S : Nat → ShapePages) :=
  decide (0<(S 1).length) && ((stageTable N S 1).entry 0 == (0,0))

def lastTest11 (S : Nat → ShapePages) :=
  every (fun i => decide (((stageTable 11 S 11).entry i).1 ∈ lastEleven)) (S 11).length

def lastTest12 (S : Nat → ShapePages) := (S 12).length == 0

def DictRows (N : Nat) (S : Nat → ShapePages) (L : Nat → Layout) :=
  ∀ k : Fin N, 0<k.val → ∀ i<(L k.val).dictLen, dictTest N S L k.val i=true

def ShapeRows (N : Nat) (S : Nat → ShapePages) (L : Nat → Layout) :=
  ∀ k : Fin N, 0<k.val → ∀ hk : k.val≤11, ∀ i<(S k.val).length, rowTest N S L k.val hk i=true

theorem base_good {N S} (ok : baseTest N S=true) : (stageTable N S 1).contains (0,0) := by
  obtain ⟨len,root⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨0,of_decide_eq_true len,beq_iff_eq.mp root⟩

theorem rows_good {N S L} (valid : N=11 ∨ N=12) (ds : DictRows N S L) (rs : ShapeRows N S L) :
    ∀ k : Fin N, 0<k.val → ∀ s, (stageTable N S k.val).contains s →
      row N k.val s (stageTable N S (k.val+1)).contains := by
  intro k pos s hs
  obtain ⟨i,hi,rfl⟩ := hs
  have hk : k.val≤11 := by have := k.isLt; omega
  exact testRow_sound (coord := coords k.val hk) (ds k pos) (rs k pos hk i hi)

def certificate11 (S : Nat → ShapePages) (L : Nat → Layout)
    (base : baseTest 11 S=true) (ds : DictRows 11 S L) (rs : ShapeRows 11 S L)
    (last : lastTest11 S=true) : Certificate 11 where
  stages k := (stageTable 11 S k).contains
  base := base_good base
  rows := rows_good (Or.inl rfl) ds rs
  cuts := elevenCuts _ (by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := hs
    exact of_decide_eq_true (every_at last hi))

def certificate12 (S : Nat → ShapePages) (L : Nat → Layout)
    (base : baseTest 12 S=true) (ds : DictRows 12 S L) (rs : ShapeRows 12 S L)
    (last : lastTest12 S=true) : Certificate 12 where
  stages k := (stageTable 12 S k).contains
  base := base_good base
  rows := rows_good (Or.inr rfl) ds rs
  cuts := twelveCuts _ (by
    intro s hs
    obtain ⟨i,hi,_⟩ := hs
    change i<(S 12).length at hi
    have hz : (S 12).length=0 := beq_iff_eq.mp last
    omega)

end Astra1182.Large.Board
namespace Astra1182.Large.Board

theorem slice_split {f : Nat → Bool} {lo len : Nat}
    (a : slice f lo (len/2)=true)
    (b : slice f (lo+len/2) (len-len/2)=true) : slice f lo len=true := by
  have le : len/2 ≤ len := Nat.div_le_self len 2
  have h := slice_add a b
  simpa only [Nat.add_sub_of_le le] using h

end Astra1182.Large.Board

/- Packed copies and relabellings for the minimum-degree classification. -/

namespace Astra1182.Packed11
open Astra1182.Large.Reflect

def shapeP1 : Pages := fun _ => 0

def shapeP2 : Pages := fun _ => 0x1

def shapeP3 : Pages := fun _ => 0x3

def shapeP4 : Pages := fun _ => 0x3b

def shapeP5 : Pages := fun _ => 0xfde716b0a3

def shapeP6 : Pages := fun _ => 0xffefe7e3dbd9d8cbc9c7c3bcb4b3b1aca5a37e6e6d6c6766635c3a391c

def shapeP7 : Pages := fun j => (if j<1 then 0x7e8430c06070fcf86180c0e0f9f0430185c1f3e086030387e7410c060707cf82082c2e0f9f0410185c3f3a082030b83e7410406070fcf06180c2e0f9e0c30181c3f38186030383e7010c061707ce02180c0e1f9c0410585c1f38082030b87e7430c060703d084182c1e0fa10810583c3f3e1020b0783e84204061f0fcf84080c1e1f9d0810183c1f3c1060b0783e7820c060f0fce04180c1e0f9e0810583c3f381020b0783e78204061f0fce04080c1e1f9e0030583c3f380060b0783e70004160f0fce00080c3e1f9d0830181c1f3a102030b83e7420406070fd084101c1e1f9f0820383c1f3c104070787e702080e0f07cf00101c3e1f9c0020383c3f3c0000f0f87e700000e1f0fce84100c1e0f9d0c10281c2f381860d0381e701041a170bcf8610241e0f9c0c20483c1f38084090787e70100121f0fd0061c383607a00438706c2f3c0870e0585e7010e1c0b03cf020c3836179c0418306c2f3e1070e0581e742061c0b03ce840c1816179c0838702c0f381030e0d81e7c2061c1307cf840c18261f9d0818304c1f381030e0983e702060c130fce001c38260f9c0038700c3f3e105060d83e7c20a0c0b0fce841418160f9d0028702c1f3a005060d83e7400a0c0b0fce800438360f9d0008306c3f38105060d83e7020a0c0b0fce001438360f9c0028702c3f38005060d87e700021c1b0fce86182816079d0c30601c0f else 0x561870f0f87ea030e1e1f0fd3021c3c3e1fa40418787c3f44083070f87e9c2061e1f0fd2840c1c3e1fa30818383c3f42103070783e902061e1f0fd1040c1c3e1fa00818383c3f480070f0f87e880061e1f0fd0000c1c3e1fa30828383c3f42105070783e8400a0e0f0fcf80141c1e0fa30008787c3f42001070f87e7c0020e0f0fd004141c1e1f9e0828383c1f40005070f87e7800a0e0f0fd000043c3e1f9e0008387c3f3e0050b0783e7c002160f0fce80042c1e0f9f0008187c3f3a001030787e7000a160f07ce00042c1e1f9c0008187c3f4a1860b0787e8c30c160f07d106182c1e1fa00c30583c1f44186030f87e8030c060f0fcf06180c1e0fa20430587c3f400860b0787e7810c160f07d002082c3e1f9e0410583c3f3c082030f8)

def shapeP8 : Pages := fun j => (if j<2 then (if j<1 then 0x17e22fc25f60be517c92f8c5f0cbdc17aa2f525e68bcc96f82de85bc4b7816d82da85b44b6616c92d8a5b0cb5c16b42d625a70b4c96952d265a34b4595f82b705664ac5958728e851c49f1937826e84bf096e12d4259a4b3096392c525864af094e929c252e4a54947928d250e49d093611f423e447c48bc10ed21c6438485690a3213c4238846908720f841d483a107320e241c082e105620aa4150829905220a241348261047208a410c81e1035206840cc818901e203a407080b9016202a404c807900d200e3fc87f20fe21fc23f487e70fcd1f983f187e28fc31f643eb07d28f961f263e387c68ef81db03b347660ecb1d923b1c7618eb81d343a647468e8b1d0e36c46cf0d971b2c364c6c78d8d1b0e35e06ba0cf419e231b05f60be916f42d685a68b4a16922ce85990b1e16362c6858b8b13161e2c385868b0b160e2ad85598ab2153c2a3c5470a8d150e27c84f5096611e823c847888720ff81fd03ee07d90fb01f583ea87d40fa61f443de07ba0f701ed83da87b40f661ec83d887ad0f581e9c3d2879e0f3a1e703cd879a0f321e5c3cb07950f261e3c3c7078d0f161e1c39d072e0e5a1cb039387260e3c1c3c387070d0e161c1c37c06720be813e023c03f807e80fc81f883ec07d20f981f283e306d80da81b3036305f00bd0178827804e809c813881f403e407c40bc00b3013c026c0478063005a009c00e800f else 0xd45c28aa5152a299434a86850c8a189430a8585098a129424a846508aa10d41c282c5054a0a5413282550469bb137426e54dc89b8535c26ac4d549aa535326a54d469a71334a6684ccc9989330a6384c5498a531326234c3498651bc22fc45e88bc517822dc45b08b51169a2d145988b15161a2bc45688ac514ea29c45368a6514ba29545268a3d146a28744f289e1135226944d0898d1312261447888e911ca238446c88d11192231445c88b5116222b445488a5113a226444a888d10f221b44348865107a20e441a882d103a1f843e087a10f221e143b087510e8a1cc439287150e1a1b8436885f109e21354268847508e211b4232843d086a10741e283c106c20d441a4834506620c6418a830d05a20b241627fe0ffa1ff13fe07fb0ff41fe43fc27f60fea1fd13f987f24fe29fc33f707ed0fd89fac3f387dd0fb81f6c3ed07d98fb29f643ec47d84fac1f543ea47d44fa61f4a3e927d18fa29f433e707cd0f991f313e587c98f929f1c3e347c64f3c1e6c3cd479a4f341e663cc47984f1c1e343c6478c4f161e2a3c527898f129e1a3c3275b0eb49d683aca7590eb19d613a7074d0e989d2c3a527494e919d1c3a3271c8e389c70386870c8e189c1a38327058e099c0e31f263e0c6c98d8319c632cc6518c9318e6318c6198ba317262e0c4f189b31346264c47988e3116621cc3c18583092610cc1c17f82fd45fa4bf4) else (if j<3 then 0xac6f18cfb19e6336c6698ccb198631ec6398c3b1866306c5f18ae315962b0c5358a63147628ac50d89e311c6232c435883b0fa61f2c3e187730ea61d2c3a187330e361c4c38585e30ba6172c2e185730ad6158c2a9854b0a6614ac28d84f309a6132c239845b08760f0c1b1834306460c2c1618263049608ac10d81c302c6038bff17f6afec5fcebf957f22fbc5f5abeb17d3afa55f3abe717cdaf995f1abe2d7c3af6c5eccbd957b22f585e98bd297a4af465e8abd0d7962f265e4abc7178d2f195dc8bb6173e2e755ce8b9cd738ae705cb8b96572c2e555ca8b94d728ae4d5c98b91d722ae435c78b8d571a2e335c62b87570e2e1b5c32b85d70aae135c1eb835703adf45be4b7c56f82dd85ba8b7496e8adce5b9ab7316e32dc55b86b6d16d92db15b38b6696ccad965b2ab6396c6ad705ab0b5516a62cf859d0b391670acd8599ab331665acc9598eb315661acb85958b2a5652aca35938b265646ac8b590eb1a16322c6258c2b1616262c4a5892b119622abd85798af155e1ab665654ac99591ab1e5636ac6958cab0f561cac2d583aaf855d0ab89570aad85594ab255632ac35570a9d15382a6854c8a989530aa5854a8a949528aa4c5494a9255232a455486a8e151a2a325458a8a94fc29f053d4a7a54f429e253c2a7614e929d15394a7254e329c35370a6c94d8a9aa5352a3e147428e251c2a36146528c9518ca30 else (if j<4 then 0xc81ab0352069c0d181a1033606640c7818b0312061c0c1817902d605a40b3816302c204e40958129024e048c08d8119021e042c08380e501c6038405280a3011a021c0328062ffc1fbcbf787ed6fda5fb43f677ec6fd85fb03f397e70fccdf98bf307e56fca5f943f277e46fc85f8dbf197e30fc2df84bf077e06fbd1f78bef07dd8fb95f723ee37dc2fb51f68becc7d8afb0df5a3eb17d58fa95f51be9c7d2afa4df383e627cc2f949f28bdf37be2f7c1ed9bdb17b60f65dec9bd917b1ef61dec1bd787ae2f5c1eac3d517a92f50de9c3d317a32f44de85bd0779e0f351e68bccc798af30de353c6678c6f189e30bc3a7872f0e1e153c29784cf08de0f3c0f781cf02de03bbf877d0ef85dec3bc97786eee1dbc3b7276e2edc1db43b6276c2ed61da93b517694ed25da33b437670ecc9d98bb2a7652ebc1d743a7974f0e8e5d1c3a297436e865d07ba0b740ee7e1cf439e473c6e785cec39cc7392e715ce1b9b87358e6a5cd2b9a372d0e589cb0b8ea71cce38dc7138e17170e2a9c54b8a67146e1a1c30b7f46fe2dfc1bf237e16f70ded1bd8b7ac6f52de95bd1b79c6f2ade4dbc6b7706ed0dd89bb0b6f86dd0db85b5c36a96d46da65b45b6876cd0d991b30b5f06bc2d6d1ad635956b26d61dabc35686ac4d585a9c352c6a54d4a5a9335256a34d465a87350b6a0ed191a31b4616858d095a11b41c681ad01d8ff31be637 else 0x21ffc3bf873f0e3e1c3c38386df0d9e1b1c36186c10cbe193c32386430c7e187c30786070bce178c2f085a70b4616842cf858f0b0e160c2b385630ac214bc29385230a3e143c28384f1096612c424b84930922123c243848308e210cc21884170826103c203839907160e1c17b82f305e209dc139827104de099c1318261047e08dc1198231043e085c109820f040e07e40f481e703c607840d)))

def shapeP9 : Pages := fun _ => 0x24841c90819200722f8243d0c83838fba11e7063b58473918e1071ab2233e1467c18c20f17b1a2f6145ec18bc8d1770e2ee0c5d438ba39174362e83c53b089f31132262541c3fd0875890e306195842f9485b230ae3214c2c288383e6307bc20af0410b081b5102a8603cc4058980706fb84df5f83e3d07c760f8245ef87bdf077bc16f781deec1bd10d7a016f401dc792b8ee16ede0dd789a570b42e167a78cf49d9e8eb3d0f679c2ce385964c3288664f06be7c1708dae1195c216b8069700cade195bc26b782d4f6628ee851b989b71534e1a5be84a1d08e7a11bf4237e1465d08cb851964a23c63e2727c46cf8879aed4335e0627c0a27093dc324e8e49d1893a192707233f0467608cbc118e8231b04576078438e2cc1abe032c78658708ec311c8e238e446e288dc3119922230c43e187f8b0ff0e1f8f03f0f07e170fc1e1f7c03eec07dd40faf01f5d03e8d87d0f0ea9a194cc2c46853d8077320b3601653023d8045b00127002318013c0023a001d000360003c

def shapeP10 : Pages := fun _ => 0x2730539816907b481da016d0076192ac05d4436a21951059991cb4f05287260f0793438660b9c

def shapeP11 : Pages := fun _ => 0x7806e02dc03a4194816611c60f0263

def shapes : Nat → ShapePages
  | 1 => ⟨1, 0, shapeP1⟩
  | 2 => ⟨1, 0, shapeP2⟩
  | 3 => ⟨1, 0, shapeP3⟩
  | 4 => ⟨2, 0, shapeP4⟩
  | 5 => ⟨8, 1, shapeP5⟩
  | 6 => ⟨29, 3, shapeP6⟩
  | 7 => ⟨136, 41, shapeP7⟩
  | 8 => ⟨1174, 8, shapeP8⟩
  | 9 => ⟨158, 11, shapeP9⟩
  | 10 => ⟨18, 8, shapeP10⟩
  | 11 => ⟨8, 5, shapeP11⟩
  | _ => ⟨0,0,fun _ => 0⟩

def layerP1 : Pages := fun _ => 0x1

def layerP2 : Pages := fun _ => 0x1

def layerP3 : Pages := fun _ => 0xc40a404

def layerP4 : Pages := fun _ => 0xf9af552d362bc0cd56a40a3020b0608c91120401a323058a06182822a50080f8

def layerP5 : Pages := fun _ => 0x13ee6dcba9371e8ad4595370e89d4197f4f65dcb9a6f4d647d3396329651ca584709dcbbaf502ab514aab45289551aa742e8949192063cc3c0e31a62dc6307616c212324a31450124989280800e410730e5188010510820c4108100022749c128961241510c140f013048250900e0340c1fc7a1e47800807019ff7f9e17801f00448108a8078843f4fc3dcf65a07e96f0e900ee254120

def layerP6 : Pages := fun j => (if j<1 then 0xccc0cc80cc488c08c1888ac809c807c80bc7490807080b8747884b47cb07cac708c805484a87c6c80a474a07c9c7064809874947c9070647c8c7064781c80887c6880847c80747c700480787c74747070047c04781c70547c18746c70687064700470603c4c3c1868583c483c445854645460601c5c5c581c545c504c185c4c1c481c444c404408440c14081418583c4c384c344830442c4c2810204c241020481c44184c141010100c100810043c042c043004280420041c0414040c0410000089844b104111040e20610007fc12809301007583aa08e046007c10a01e03f007403810408181900c601802e005c02c0151bd0de46ae3561a58d4069e00301900c402000f00737e9bf2d2869383f00aa054015873c39c49924c0e74738e2370e1bacdc86c135d2ac9558aab55527693b29e04efb5290c283769741c126e93020d90686941ab0d306943480da06a034c1a4002004001dbe48894443480b9a5cc1ac9718b8ad30437a1150dc8441c10d60a801f942fa17906a8341111e34f187633b107e000209604a94a49fc21822802349ec1ed04313d43d811922410740c41bc20e016c3761b307006b14ca37352f0d25708a3a519aac5a4248322cbc7c23037258d2bc06901110152c4d5d2a024ec0364d2136c00000174558d8108b6783a1262c0c743c1246b800222000000000006b0aa9d0000e240000000210000040 else (if j<2 then 0x1fa15f611f561f021f455f021f209fa05fa01f419f9fdf5f9f60df139f535f53df0c1f209ea05ea01e419e9fde5f9e539e535e53de0c1e1f571f17149d9317145d941d941d5ed71e9713dd92570c1d939cd35cd3dc8c1c93dc4c1c54dbc05bd49b941bd45b941b939bd35bd3db8c1b939b135b1e5ad41ade1a9dda9dda5d9a819a819a4c1a8c19de5994199e195dd95d9941994c194c18dcd85c985c981c585c185c180c570ed6cc56cc5685d842d842d81d171d56dd16dd1682d7c5d782d782d75c965cd61c960c184c1794171456d416d4169c165c561c160c16c2d645d602d60c161bc81b881a515b5100551b1114151414d41498d15ad113551a91008c53541353d3535a4fc44f8052998f9412941258cfd88f9352808f808bd351da0d19cd198d194d190d008d18ca588a408a45d102d102d0cc110c1042cfc5cf02cf02cec5cf82cf82cf42ce85ce42ce4c0f8c0f0c0e4c0e184b45cd82cd808b4c0d934cd80257c25788d749970216c213cc4c0c478bd68bd64bd64b960bc54bc20bc20b864b55cb558b150b554b150b13cbcc0bd4cb404b548b140b544b140b138b534b53cb0c0b138a934a930992c2128212498e820e420e008dc0924890c95203d1c3d18a1143d103cf4a00894c0a10c91083104310030fc30f49cd430d030cc30c8300890f898f4981898f090c490ec8cc48c2090e80ce40ce00cdc0cd888d40cd else 0x2a21a9e1a9a16961a92168e14be11661a8a168614ba10c61682127e127a0c221a761672166e11d214a6126a12660d52149a1262125e0e5a12560e520e4e164a164611e616421082123e0d42163a107612360dde12320e2e0e0a120612020c1a11fe0dfa0d3a0d360e0a0a060a02041a09fe05fa060e013a0536053e00c20229fa25f8f5f42dfa21f61df619f02))

def layerP7 : Pages := fun j => (if j<11 then (if j<5 then (if j<2 then (if j<1 then 0xc9a98ce1923709e1e982e8f291e1e182e1ad08a64b9c50895041815ad12651540153c15c40f6015a80f44020c0e480f5c0f4001640e44127c126010d811f811f4034800d40e780d7c0d780e740dd02b942b7838743a2c2ac429702830277c1b2c1b1028c81a4000d01abd1f141dfd2aa80d5c28c41aa828341b301b141ba4078c94d4142808b4055012c80f640838078c465446742d58ad581a7c1a5c395430bc17a12cb0aeecb0a12cb01a80280c276032348e0c0d6000ac13b0962f12ca8f6606e986c9086307b68f458f25070a0e7883648dcc08f288d695868866956a884a954e882f0de48de40dc88dc80d580d208d3c0d20082e80c480a88038001c000080c400a841ff2916eb842cbbe736105ba0998f5af922a8c1c29cb8682c08c700000001b91ba13ae83c0c627822904ae047372954428a32a9aa86128bf1d8269021a53f3d40630a4610d40e882c94818c1d31e780004a400000000000003f11d1dd666aa49d229821b0ab60f882d64250510598f4a5aaa24d20000d549a40000000d40621000000000000000002259671a639496f0d5400050cba4000099a000207400059c000000000000a00500296662b240e800142600014f8000014112044840906e1080c082009870ab4928000e5200021f844822408908422d887c014084022430208099098e8126089044802810608324088183022000c0820043e29e else 0x83fa8bfa81bac3f1cbf1c1ae81aec9a44b9c83bd431942e2c3529210c42481a4439343528b528210813d406b010700d2420f01da41d61c5b045ac238ab2ac32900bf220dcb3da0b45b0958cb489502386b34e333220dc32a5b2899d9016fcb0b030ac225c22582240223c2198219403f4034c0151015080a92b512b50ab502aa927612760a8b428b0280ca8082764a7641110106807e107e087e007390738873806910690869001fc81fc01f803f083f0034901540150000100ac80048004388c1e30309cb09c1d881ae21d913ba1bba11d483fb131fcb1fc31e0b1e02a382acd2ab118d40bb423f9a3f93c853c6929ed30b1b0adb0b130ad0b988b983098b0983094b09401a4ad50ad502d4cad4c04d084d00188836401a4001c818828e8a8e80b448b440b288b2829043a21ba213c8d1202bbe4ba1c91e291de9132ac432c23296584532c1f2965044f04bf2b732960842f295c84132c42ac22a8bd8452ac1ea8bd044e84beab72a8b8842e8412a81000b00040003c454a4546464241fcc218421442f4b49c00ec2b0a2b062c0227bca7b8a8b4a84c391d35d4b7c8b52c3480049d015483f1460ac5621eae92229eaa9206c1f88eda0ebe41dc425007768772424c0847082b075a8e108df487560df003489ec6baa81b853ac49ad938713be01b98a970a0321af01aec1aac1d889e061e023f2c9f8a2ac4aaa89b94ba189a9) else (if j<3 then 0x8c26842643b2cbb2c34b9b54c353034c0349db481b48841c041bc3870b7c92224a2240dc90d210d24b54434b8b4b8349cc8390d29c4e834c1b4c134a5b489b4a534892798a798277c8d450d293d0c3c602fec2f400b200a7438702498a49837c8177897780a588a580d588d3c80388258025414a413f8023413d807b4021807b00464114006f006ec112006cc10741e409e401d949d941d90816ca99429783159315528cca8cc120c920c3c7c116491642c68050885082bc00460846004ecc648bebc04ec45a0bea045e4317431582c4ca808ac4c3b2db7c9bb34430c2e0d2e1034842ba4aba42ae0aae03800b80037e4bb10bb1037e43481016c04448444038083804a3ea2dec996a236ca00158022a01d081cec090c1d041ce8086441a01e501e4c0fe80fcc09080fe40fc808604586423e4585c23dc5ec25b046604644465c4221c3542f418b21afeda570457cb154b960361823f037d038cc45cc45c8327431cc309a309644f43099c4f048349a411a40aa04b8242f4c222c222830042f483ef839203174b1703158b1542a004564c5484560c54446403480c24cc1a4a26838ac38a8389023fa20b21d6a20b19d69bf20bf2024e0a4e0258ca58c3191b18da241a23da1992195317531711d051ce944e9c1a122d4224422204504486c483d3db4bdb4459012b492b40f508f5006c8885088500e8c8e8c06c83d182ff41b9 else (if j<4 then 0x81e00c0e00606803030018160080a006040030240101000807002030030040180a00c000060200200801806008020020080000000113091300821112c082088200259881c881c025908180258808208008800025507fc02548081825082500081024c008080800016875887580239075402388238007d8234807d0230007c807c0016021880790214007880780015807480740015007000148014041084100191040c019081900061818c818c006100608060001201708170005d005c805c0011805880580011001080100de88de80d610d608d2d8d5c8d2d0d2c8d2c0d220d408d40000200c880c800410040800d803c800d000c800c37e8b7e834a0b4a000548054073c873c12649264126112608e748e710e708e70388c9b901b042ac8aac82ab0aab02aacaaac2aa9a7618dccb4822184a18441c0a4dc24c02780a78027692768a768107110709069906c906c106910688d288d280d2186b0869906ac06988698069186948694036883680351035083500349800180208020000900088008034c97341730171817142185a0dda1bc211421b821101a811a809a7c9a60b190318c3e783e74150115009500217ca17c217820d4a0d420d0088c888c08881e349e341d8c9d8c07e487e439183b64bb6435d02e44ae4420e0a0e04594c59444ecc4ec256828090d640e0835359a781a60348dc1e241de41da41e1c1ddc1d9c26 else 0x4030b62105510828884148420a02104d1081f8841004207c210491082508412042074210381081c8841504209c178311082608412c4207a2103b1081e08411c4208a210461081b8540c442088210361081a0840d442082210320f0180760ac3f0621e82a0f41487c0c43a0561e02a0f01487c0c03f0541f8290f81507c0a43e04e1403009c1804e0b4270581d831104150820a42705e1382e104130740c42805e1402e100150800a44004c1f02f0f81707e0a03e050130310f0178780b8260601d82a0ec1484c0bc2605c1e8280e8150740a43c0501d8260e8130500a8280521382a09c1484e09826054130290981384c0a02e03e1c8060c80e8700183703e1b01d0a8110560842a042158200a8100580542b0261a80c0ac0805404c2a0201a00c0a8048660182e018190110ac0f0540702a02e188110ac058560383003e1800c0c00905607c2f02c150160ac090560302b01e1681d0b80905a0442d0141581d0a80d8580502b0221580a0ac068560682a034150150ac0c8540602a0281481609c0a84c0582602e1401409c0a04c050250220480c08c028440142300c110060900303a0141d00c1180806c0384201c1f00c0f007088040380181c00a10007068040300202100c1000607c0383c0181d0100e00806c030340181900e0d005064030300181800a0b8000580002a008140040380004c01024008110040380204000))) else (if j<8 then (if j<6 then 0xe4a01d0d40d11a1748b0b62785b0d00989e048030f84980724801904070910f24081c2103c92016c8f0bc470780b00c91a1e0350324601022c2d09e16434022278112280f112078880064385e2080f10c1e48103c428792102f1060204d03a0c0790603c104074810304005c1fc2e0ea1d8760de398721d8380ec1b87e098308761f4260c01d0740de3e06b1f0340e81c0740dc3e06a1ec260f41304e0e83986f070358381a0730e03986e070350f2130730e63c04c1cc358e61a0730d23986a1d4380ea1bc750dc3b8661d4368ec1b02a0cc3a86c184380c01ac600d43086f184370c01a0610da3a06c180338c21b04e0d62706a138340e61b04e0ce390631c4318c81983d0c41e861174330e018c6f0c4378611b8318da1886d0c2360621b0308d617c490cc330631a8310d4184650c6348621a4308d0188680c23385f06033030194180c833062198308cc180650c432861194300c817c620c60186618c310c6184620c431061188300c218c600c43006117c310be1845e0be2e062170308ba17c5c0c027062138308b61885b0c21385f06031030184490be0c06000c2f8b4178590bc2c00115c2c88c168560bc2280e1282f088038550b22a05a14c2f0a40382a0bc2880e1402c8541682a0b01a00e13c0709c1744d0362605c1182d88a0404b0362200f1282e04e170490b82405911c0688c164030b82280d1100688603 else (if j<7 then 0x8064630063180318a4c8c6264619323041917e0c8c00645f1322fc991804c8be2645e9322ec99178018c000c5f8062f899174018b80645b8062dc9916e0c8b400c5a0062cc991684c8b1264579322c09915c0c8ad064558322b09915a4c8ab264561322a80315a018ac00c559322a00314e63040314201881c04e1485a08530c2018413c0314a54040304279801c04e1425f8702dc4917c278b20e02a0921384f16418c4e1382989200c4f0062742a1245e88b2f045976260ba116018992e4459702604e12c018982dc448a8224531121508924c1596c10093080578932d4201680acb40804c8932c048162248b111e580922c047960244b3080590402c81595e248261205788f0984904c2442611e4c892264479602342611a5788a2c44595e22cb01164c88a26445960220b1112580890984595e2242611013089264449402109f108468772b83b15a1d89f1045488128c42158148ab0fe4f0842a8291521fca80ec4f0822784314c2048a0a45108429c3f9121489b1085307f2943b1362189b1044f08526c4293e200a40a451883288419421489e1064d8832684313e214820a41605228041902148350a44f8832343b1322189c1024c885278400322109d0fe0c883264421381fc991064c8822684093620003108018830a03f9341fc991000187f2143e0541f09803c4101f25c041020689603a4205d1ec0f12a0202c03 else 0x7a683b9331dc990ee4c4772603b92f1dc970ed4b476a583b4af1dc958ee4a8772523b8991dc308ee2c076a503b5271da930ee0087724a3b4261da000ed49076a463b522000908e84800ca3e0651e1d0818194080c9de024ee0128f0d100c75a3a0951c1ac8d8064200f2340190603c8c87b4600122e0711602e8a81c4500ba26351121d0888e744010a1e0850e0f68687b430012160090a1a28480e4200720e0390601c82821410109f2394f41ca7c0e33d0719e8388611ca81851408289ee391010a280051184721ec384ff1c07b0e03f8289fa144031c87e0513ec289e8384f81c07a0e000871806384f51c0018e0008701f4374f91ba7c8dc3e06e9e8374f41b87a0d93e06c1e8360991ba308dd1846e1ee36c191b47b8da1846d932368611b47b0d70086e80636cf51b4018da0086d1e835c021b0018d700c6b1e6350f21a87880c3c0061de030ee018768d100c6a1a8310ec164688c43ac5904c340ea19a270cf3a4661d0334cd188738b2324679cc330b8188418b2098679ca330e4198718b0388581c22c8e01906f8b0378591ba3201819a6e0c9268661b62c00819a6b8c9368591b23205b1986c0b235c64030330081986b0b0354581a82c8d3190690b0344591a03202619a678c91386619c2c0cb192668b233064192330b8164658c8098660a82c04e194650b0324651903202b160130ca31c6404c3242a160018c)) else (if j<9 then 0xd0f7264b59313dc9a1ee4ccf7262b51345a898ad23c9681e4278f259c752cc0156500ab207d5580aaaa055541a6a98e858c0cac40652200ab08225806a2be0695e044ae81a5506a2b80855b042a88185683eab206958034ab8d25580d2aa069541a4a98e75480a2a20514c188a58c45405ea9e2f52a25a9512c5385ea9a2f46125a3092c49c95a504a9282529392a49c94a4e4a14c17aa58bd0009584c4a8262520012a000948004a1232549192948c92a464912a242a51205288fa544812a23e9511e18490a924814923e309201848f8c24792723a9391c4a08da4e46d232409191f0008e800470262360011b48c8da8a45144228a19144a88c28445085228251141848c1704113f208a41174f88228e45d2722ea09145008a0544513d208159045188ba784100522e001174ec822744112622e151040088b8543c12422c9191651484a8842543212a110921484894424b81f29f8f94f87ca8242540212151094f47c8563e53c1f29d8f94e87c8543e42a1de131130008980044800222919132e081a7e409232209f10209886800434002189190d48c8504c420002100010748c841703e13f1ee9f0f748c8327a3d82b1ea9e0f54ec7b2743d42a1ea150ee008810c2400611fe4c8fe1847f0043f8021f8010fb0087b8c23d8991ea308f52647a0c23d0611e6010f50087a0043c82a1da9c8ef4e077a6e3b9361dc9a8ee0207 else (if j<10 then 0x44c29a162ccf3186758b33a069a4030d201868c3a3402119f0e8cfb0a6818a33ec299f620ce032690f73487b9a3008d23106818933ec419f064d11ee688f7342c319e61cceb0c674f73400c99f3dccf874670023440119f030cf01a6740c33ac299c008ce9ee67184092c184953c480ac630912b8c115a3dccc3020d9800547b9995fca49ee65cf732c1518c5f81b2fa0a97b2b84695a5f0a4a804e82a272b41023dcca1ee64c4f2047b991158be90c54c562a443165158b20ac5042a2faa01650a8b228054c2a2a4151415009b0544d5681fc278fe008c610c570562b843178158bc0ac5280230e01184008c1004604022fa43151158a890c58c562c62b140500b00545817b2984694c0a89e2f44d172268b40fd13c7b2f20e97806cbc02a218ac2ee5245628e4314e158a68ac4f9402981514b0a89da804d02a266b40fb13c7a83056c182b80c15a060acaec524182ae2b149060aa830540182a20c14f060a9830550182a40c14e5d89f8305345627e0c14c5d4992e83f173262a01325c898ad03f04f1e8b88db030a501a5240c29206148008a480451c0228806143030a001a4fc0c27e06142034a08185040d27c0613e0309e8045040227e0113e0089dae04c56f262b70fa500988544c5681f4278f35ac9d2d44e96b26cb69375ac9bad64d56c26eb51365a89bad44d56c264b69345b498ad84d16c262b61333dc9bad64 else 0x6013caf89e419b2140d886b6c0358007f4003f8d786b48835b5e189233f491062020fc0307dc0c3ee061f65a8fb8107dc083ec041f55a8fa0107d0263ee001f7000fb2467dd233e8919f35ecbd91a5797c2bcbd17b5c8af09e5784f20ad70ea6b4753583a90e1d4d58ea6a875352001a8000be80069c6334c318f73ded28c669063054698023dc7b9ec68ceab44754f73d4d08c0680601ee7acf73d20c9e83dcf433e3019e180ce9d5670ea8047a19b396cd1cb66495832798f73cccc12b008f310c73c5639e7b9e3500e785473c2a34a011e2064f09ee784f73c07b9dd064ee1ee770f73be0c9de3dcef1ee76c023c2011de008ee004764f73b0cb0c665c630307559717e0c1d4060e9b2c2fd9515a0c1d2060e88307381839e0c1cd060e603071c183880c1c3060e3030714183840c1cb2ccd2030725942540c1ca060e4030704183800c1be060dfb264a82a3480c1bc060dd8306e4183700c1b6060dbb2438d200928f849158c710c574562bac883a6401d31e36c023601518d500bd0545e97b2b64695b5f0a50046b57a274b913a5a0820046ac4f206011aa500c8854644562fe43155158aa90c59c562ce2b1430a8bf2805982a2cca01540a8aa0545094026e151375a08009e3fd8d34ac59a5624d131068988342c31a5108d10746883a342211a40e8d207468d8d33cc719d634ce8186958a348c29a4614d1b14689853)))) else (if j<17 then (if j<14 then (if j<12 then 0x212788bd3a484152420a9178548853a422152114e9028548142a3f0bd986234b8af85c57a30cb917113cb889e439e10a8e00847801fbbe0c1de47a1523b774252c6111dc1249d20a76c1eaca1ad7b3184697a74c1b37a571722f0ed15813c89a788b82a458152204e90805483d3a408152030a8fbaf66108d2e0be16f5e8c12e45b44f2d82790d7641fbb00fdd733691a3b7586ea74875234701521d7541eb8e0f42a3fabd98d750152468d5d3054bd18a748a4a468cdd12922791248d182468b9234581521f4e9070548393a404152020a8fb2f66148d2dcbe16e5e8c1ae45ac4f2d62790c7402539e129ce1ba00229734252ba129cc1bae58e154823a468a15108ee5208725040547edbf2944697609912af85d80044a002246f4a52e45d92344a2797672081a4688826440002200010fa468813a41a1520d4e9008548042a3eabd980234b52f85a97a300b916a13cb509e42dc70dee30447144900087400438e10447104938611dc205ee09fd4e9043801b5650c4df978234ba80085dbe28e002160010ab7a5e1722eade1476ec810008400041e0020e4e9000547fc2a3e8bd981234b4af85a17a302b916913cb409e429221020020a6e81eb720f400412dc03d6dc1e814821b60da052060290281a8100d40406a03029020148080a40605200029008147fc00408002030010136a7cc2a3e6da160234b02f857db32c0b91 else (if j<13 then 0xacc195647bab23dd589eeab81955a7baad3dd58032abcf755e7baac00959004abc0255a012aa3dd549eeaa21738f0b1bd758d11eea8dd63c30a9c63dd524286f0f75447baa184ce3c227861238d031bd844d12e66f05650e7ba9d3dd4e054a1cf75347ba973dd4a1eea4cf752c7ba9583d3f41a9f8564f2152793dd471eea3e104ed07a768393b41a9d8864e22b271501388549c42a4d7059df830de4166f000517039df828de40e6f209383041c181cd0004a2606242da9202c89000aa1c0050e002860014280aa10005080128700942004a08004fe02a7e0013f0049f8024fa0127a0153c8009e4004f0012790013b0009c4004e00026f0a9351e89ae054d67ba6c811354069a8004d70126a805350329a8f74d40126a7ad322f67c2003d8ff9ec7b9303dc97d7a3e0ff1ec7f4f63d6981eb4be2792f7f096bf6999fa25af5a667ad2ea982bd4b15efa2637d1313687b1f93a40c2677e0e901899df74bcd99ec7d8e92d499df53a4042677d12f3e64b4084ccb526502132be42bdf115ef5a637ad312f67b1f03a4132677bce900099dee4bcbd1ec7b4e924699dec3a4f5a5e13c96a46995234c691a620013000097c264bc0025e48d2f3d4151e90a89e23d0012dbd0151e70a81523d0a9153cc1bd234b4db86f59840aca205e5140bd98e7901d04c95de3074002570012b2f4639e207491a576d81d09e451234a815a424f1 else 0x61200308001839e4ad80060c003058bd5b0acb9e115c6b53000a971a78ac8005fc0c2fd0017e854ac96a5fa002fa3cd541e4aa0005f3182a88bd5410cb70565b907a8c0097bc0c991a7174d30ba674e3b3871c005eab99df0157a000bd23238f189c77ccef804bd198242012f3001781e6a68f25351829a8bd4d10cb44565a307a8050167054b3a1952e9e2978353fa80a5c2a52e2b27f0a93dc54ba0055da002ed0017645cb9e2d5cf16ae600976c56b9e2a5cf152e600975458b962b5c9152e40217444ab8e245c7122e203573818b9c0c5cd14ab08a16fc4eb7c0a5ce042e70217344cac2255bf122df02172814b90085c9122dd81171c06b8e035c402ae700173800b9a1856111adf8816f804b9e0f561022df80d6f804b92035ba012e300970278ac0055be002df0016f054ac0025bed90ba0016e4447862138d102d787cf0c3c71a035af0e92080d6a406b4d4c174a58a92c931b687861c38c002d76f8e0800b58005aad99e186ce3378705f324101ace00168c34a5a1852b0829683d4ac1e9ea1952c9e2958353ea80a582a52a2b27d0a93d430a3e0f51f0827283d39278a3e0e4eb06a750a94790c9d4564eaa02720a9390549b0195907bac83dd63804b200258a7bac3065601eeb00f757e0cac23dd611eeb04f757c0cabd3dd5e804b0802580012bd0095e1eeae8195727bab90095c832ad8f756c7bab50095b004)) else (if j<15 then 0xb3092995c94ca96b669213319099847ccc63e66124b2b925952d6ccd6b6652432f9219748ecbe4765cf5b297ad942d4cd24166320b305a999ad4cca4065f2032e8f198c78cc2466572332a91597c8acba44653223285b198ad8cc24365721b2a5b597adacba42653213285b197ad8cba4165320b285b196ad8cb24064f01b3180d9847acbe3d65d00b3180598476cbe3b65c7a32b3d19547eca63f6507bb313dd982d6cbd6b65d02b2b8159547cca63e6507bb2f3dd971eecb4f765901b2980d9447ac9d6a65eb532e00195800caa3c6531e32880594c02ca23b64eb63295b1941eeca4f7650b5b275a993c74c623963101b258e18c46ec620164a792c93e1911e8c88f46431b3185518c1eec962f5931ab228159140ac84565dc0cb243dd921eec8e036410231f80d8faf4c6172630152ee00992278b24056440032200190c02c820263f00b1f0a964804c88f76400cb1f3dd8f804c7e1061b07b0d80d8e41cc360d61b00b1c3c95b9f0c68f46344330d159869eec722f56f1ab1a8158d0acba0196367bb1b80d8ca80c342a61a152e80098da78adc056340031a8058c854adc026347bb195a98c000c56345900c3143c964000c5000626003128cd642d4c522f5902b2ed5a9882d4c3d6a618b530d5a985ad4c28186131a2b606183030c201860e0c3055a984c66ad96a60cb53085a983ad4c16125ceb53045a9812d4c0c00 else (if j<16 then 0x5b89686e6523732919e009b8012db8096df2636d025b6812db24c6d404b6a931b5812dac096d20136d009b5804daa4c6ce04b67009b3804d94bf6b21535948db14fad0e7c6a13db509e9a14f2d06786833bb376cda74ecd02756804991d9d08ecaa474006bf3991d2d08eca44767250738a83499af32aa0c026bc0435d9c1ae01ad700c6b937b5c029ae010d726e6b6b535b021ada8cd70056b80035c499ae004d71246b691b5b499ad004d69256b213359001aca48d65236b200357009aacdad3d6f69d363409ada0164d3a6a6805fb406d59f964cfcb266d3334d995a6cc0d365f69b348d940c2120410a686a680842400214b8d4e671b201353999a4ccad265d6a52e3529859dcc8d226369131348985a44b8d44036a53034997da4cbcd2053690a03480a9a4054cee5c69e7ab5000da8004d425d69d2e34e00da74b610a5a0852d02d001a64b210a580852c02d654474ae8e96a6972b23a5a9a4830d1c186900c3465a9a3ad4d216a68cb53458459d2d4d100069000347001a3054ce96a68600341061a0000d016a680910d99546cca88ea534740233e9486cca28ea5047401b3e93d1d49c8e8026780733b0319dc9ace80b6740433b9319d012ce80a6740433a0219c802cec0067725b3a0119d1eace8036740133a0199b802cdc0566e003370119b004cdc0366d203348f59a3d6cc5eb6611db3491198c88cc23f6631f else 0x6e813b70e9d3860a9c3282de9406f4153794f5b7056db53c6da9db6c4e9b5854dac2a6b8a0b83501c1854e0c2a6ed47b64865b2278d91416c6a03630a9b1a76d5d3a6ae15357499ce004e72ae73556b9aab1cd558e65377349b39a4d5cd26ae669e72f4eb974ddcb26ae5d3672c9ab969bdcd014e680873404399aad57554aba7073154aae035cc018e62a855d53aae9bdcc54cab80a73004398a8dcad4ae52a472951b94499cd004e6aa255d50aae519cc242ab80573000398a815753eab9267308f2ae009cc26ae569e7294eb944d5ca248e5d2372e93396009cb000e552572813394001ca248e51237294e1dda6ce2534710007234c9dda60e252e7129653f4aa9f009c7282dfd406fc1537ea50dcd266e400718c799e015c5800e2e92373489b999ccf004e2e905060138a001c380ae180070c01386009c2a82de1406ee153774f5b5056da93c6d29db6a4e9b5054da42a6b60038348dc1054dd68f6c50cb624f1b0a82d89406c4153614edab274d542a6aa13b7f099c0000e028e6fd4737d48dc004edf8276fa91b7e48dbe84ede0286f54737aa39bbd1ade8276f413b7709dbdd1ade4276f21337a001bd000de5236f491b77a31b4512da27a6b49eb680d5b3d16d9d3b6d1453670d1b3854d68006ec93375009bad12ce28868743b43a19a1d0ad0e8468741b43a09a7d02d3e8069e04b74009b9ca476a7f3733f1b902))) else (if j<20 then (if j<18 then 0x37c2933e0009f058cf7ac57bd623dd00def586f76c27ba923dd48deea4cf6c027b739bbc2d1de4a4ef0617b3392ba9c55d252f61955744cbd8185ec40cef1b5778593bcaad5d554ae9267b154aba009ec550aaea7556933d7a9955804f5cb272a923d648deb24cf50027a894bd3265e98c2f4ec17a4a4bd2185e924cf4c027a6923d248de9248f45237a27bbce185e7132f346179a01bce009e69eaf2c03796013cbaf164d76b267a73813bc8a8964d80b20267935fac8001e4d1cf1e8e78d502c9af964246f26bd59013bc709de3054e712378e91bc6af161d76b0e7a73413bbfa39e2574b08287835cac2a39e0d1cef8277895c2c2a35e0d6eb082778213bbe09de184ef0a8d78013bc048de2544b0ea1584133c148561000f0400781502c3a7d61246f051e5841539a48ddf51aef28d77613bbc09ddd84eee400778003bb099dd000ee92377547bb1865d8a78ec40076ea0bb1501d8854ec53b7249d392499db054e480276d5b37fad5bf858dfeb46e81ab74519da516dd005768003b4acdba514dd1267681a374009da054d812476691bb3a3dd1c32e8d3c746a0ba3501d1854e8d3b7109d3880a9c4282ded406f61537b4f5b7856dbd3c6de9db6f4e9b7854dbc2a6ba91bb05385c29a2e2524c0601ddac8e2246eb2b1388a0b80501c0058df93d6e815b7348dd4a78dce923b5581b948dd3d5e6e66723a91ba448dd124 else (if j<19 then 0xdbcf4e9e7854f3d2683a0141dbae0d83106e708340641b0360d0190680c8329241b48e0da4d068028349241748e0ba4d0580282d384140360a0190500c82775c0f06207ce10380c81e06c0e03207019036eb8240c4129c2088190480d8220641103208019032eb8160c40b9c20501902c0d8140640a49a0a0050512482491c1249a088050452481e91c0f49a070050392481691c0b49a050050292481291c0949a040050216f7c575c06062034e10140c80c06c0503202854f892480c91c0649a028050152480691c0300e01005004f57fc01bfe00dfe804ff8027f7753bdba55e5d0af0037f4b02bc55d5e4d6e5c027f373bbc9d9de5ccae8f57ee01bf7b955d004fdc037ea013f43d5f9006fc8027e47abef00df7804fbee47a771bd314de9054f4ac27d891becb09f5246faae279d70bceb81e6a76f393a79a153cdb11f4586fa2c27d163be7491f4246fa1267ce013e7b7df2dbcf956b7cb6ebe4b71f2db6f96da7c89c3e5b65f2270f91387c72e3e5b61f2daef96d67c9373e55a9f2cdef90087ca053e4021f2010f8ed57c4b63e2b51f0da6f8ad27c368be1b41f025ef8acf7c3673e14c5f025ef85307c097be0b11f2d86f96c27cb63be4491f2a46f95267c8013e4b35f1598f8acb7c27bbe2b29f0d92f86c87c030be2b05f0a92f85297c030be1265f00c2f82c67c562be2b11f0806f8ac37c3613e1b1df0248f852 else 0x362c0191600c8ae99452c0228dff145348a0994514ce282651413289e06456bae2a831156708a8064550362a0191500c8a632c4ebfa26dfb136fc89832c4dbee260cb131248b291c5949a2c005161248aa91c5549a2a005150618a560c5152628a53140618a24cc50186280c313ef789d7d44d17226df3132f789b7c44cbde26249145238a29345000a2801913aeb89a0c44d9c2260191340d8980644c49226a47135268980144c4922524712af66629133100e244e8cc65566201446bce0ede507461888bfc1b066219ef10cf78857ac1b266218c310c6188430c41266200c31006187f7241db8e0ede906cf588601c4300e212f906c02886014400a9f40050f8038787ac3b00e1d8070e802876014383d61b0070d80386a0143600a19de7052f282830c3115a090330c0f78607bc2f12a091330c06186030c2f186171330b46185b72414b8e0a0a7048f586001c3000e17855048028600142d0a9f28050b0038547ac2900e148050a6c284e91c27446015e300af080364c24bbe015dd0054984825401186120c308ee280570c02b8200d850913b8049d40148e12055006e47b971bdbb16110a6f6c03845614210a9eda47086c284091c20445fade2fd6f07e977bf5bb9fa094fd2e27eb70bf5b81fa276fd53a7e8153f4b91eadc6f50537a8153d4bb5f6a84fb4857da253edbb1f6a82fb5407da153edb89e7dc2f3ee079e9)) else (if j<21 then 0x8920c0390961c83b0a41a4920d2390762482b0e4158520ac79029248248e4124d2040290383452c16295971fe078a56547fb263fd911fa528a560c7f5263fa531f8618fe4cc7e1863f0c31f7048a581c52b123f97f14ac38ff6147fb1e3f165149248fe91c7f49a3f0051fac68f762c7bb123d0071eec38f56147ab1e3ca491e9238f49347900a3cd891e2c38f161478b1e3ba491e1238f09347700a3bd9b1d6cc8eb65c743de3ad951d2c98e9644731863ad831d1498e894c731863a1331cc618e763475b163ad891d0038eb61c74b0a3a58f1cd248e891c7449a398051cec68e362c71b12380071c6c38e161470492382471c0af8dc95c6e4aa372551b5298dc4cc6e186370c31b4b08d89446c52235a4f1b1478d693c6b49e3524d1b8028dc92c6c09a3628d1ac008d802c6b002358011a9248d891c6c49a358051ad248d091c6849a3380519caf8ca95c654aa32a55191298ca4cc65186328c3190b08c6944635223124f18d478c493c6249a32805195258c61346351a3100118c058c40046249231a4718d268c40146249230247180f48bf02c5f49e2fe0517b018bc00c5f0022fc97178048bc7ac5e00e2f005179248b891c5c49a2d80516efe8b37ec59bf22c0cb166fb8b032c581962bdf51645c8b37cc58bde2cdf1162f78b17bc574d62953d1469d8a29bc504d628a6d141358a09ac4fbae2c831166708b0064590 else (if j<22 then 0x59927ac492d5e49ead24a49925aac914d649ea924b53925a9491d46496a12474f923a74900224a69b24f4c927a5c92d2a49e9324b48925a3c914ca49e8d24a46925a2c91d124968724742923a0c904be49e8124a439259fc91cfa4967b2473c9239dc904b249675247399239c490cde48e6d243359219a493cce49e6524b3192798492cbe4965d2452a92796c92cb249657244f492595491ca648e512406192793c92c9a4964b2460592592491c8e48e452412792590c91c8248e3f243019238f490c764861f24b0e92586c9100649619244c892385c9000249615244c792384c9001248e112430792163491b1648d892400392361c90b0a482492412392187c8fc3a47e1b2380191f8648e322476172340091f8548e31e476132340491d8448dc1e46e21232c691d62c8eb124680723ac391b6148db1e462492352391a9348c00a4663922b1b9158d48903a45633224279138c4880324562f224499138b48802e44e2b2231491189c8702245625227119132e48802644db1222d79116b48702244cdd2216a91137c870224401521c0890f87c8ac3a4561b224019158648932244e17220009158548931e44e132200491384488c1e4462121ec691362c89b1244007226c391161488b1e43a49221239109348700a43e1f2170e90b86c8400642e19210c890985c8300242e15210c790984c830124261120f0790763484b16425 else 0x6cf25366929b2c93d924a6c724f62927b0c924e64a6c124f5f927af492d7649eb924a4a925adc914e24a6b524f)))))

def layerP8 : Pages := fun j => (if j<21 then (if j<10 then (if j<5 then (if j<2 then (if j<1 then 0x600500600600800800f00800600300100500800600800500e08d00300400600600500604400300100700b00500600700b00300300300100100900900900700d00600700514400600801201400b00800900d00f00a00a0110081861040050060c300500601400700701600a00600400500700500600800400100600500c00a00600400700300100300100300500b00400100200100100104600800200100000a00600c00900c01300d00b00604b00600600700c00900c00500800500900500e04c00600600600500700700600700514400600800500700700700700700500700700700600800600700700500800700800d00804d00600700c00700800800a00600700800600600504800600700600700600700600600700800300300600600500300600700700500804720c1471890060080050450c300600800904600800a00508c4c930b00700600e00700700700804600700500600900800600600b00b00600700600500a00c04a04600701000700800900600700700900c00c04a00700600600704b00500800700600800600900900600600600800800b00700500600700600700500800a04b00600500600900700500600700600e00800700801008e00600f00c00700600d00700804c04b00500700700700600700700700500500d00600700800500600d00600700f01100500d00700600600700600909200800e184146 else 0x600700700800700500500600600f00900805000a00800b00500600500500600600500300900308d04b0cc14300600900500600800800500801300700500800700500700600600500c0030070030050450060450070c70080cc04814300500504704400f00600d00800700600500700600600400f00908a00c00704604a00600e00500500808c04f00500700700d00704a0060050060070060050070060050050060050060050070060cc00c10800600500500f0c500f00d00500604400700100d00c00600900b00900a04600a00700600800500700600500800500a00800c00d00800d00700600500400300500600300808c00d00800c00600500500600600800600400500500e00c01000400500400800b0020028a400900b00600e00c00b00a00600600d00600700a00700900700900600900600700500700700600700800700700600600700500700800600600800500600f00800700600800700f00800800700900a00800a00f00800e00700900700a00604a00700500b04b00504c00500500500300500600600800500900500900c00800900900a08c00600600a00500600600f00900504600500d00a00504700b04700800500800800500a00500500400600200500900100600500500800f01500900a00d00500600600500600700400700f00300400600500800700900f00400300300500500600900600a00600900) else (if j<3 then 0x60080070090080070080060070070070070060080070070060450450060450490440070100140060100d200600604514410404500700c01000900900800700900c00b00710410400700504a00504504400800700700800600900700900900700700a00900800c00700c00600e00504600500600500600700900600800600700800900f00900700a01100400500800400504504400700700a00800b00701000600700600600700508809000900500a00504500600500900500504c14a14300700700700700f00500600600700c08408900600800c00501300500500b0050030060070040020010030060450070860070080110070090040020020020060050c800d0050050050030050040060061481960040030060050c900500504400400100314766d2d800600418908300108300700700700700700700700600805400700600704604600900c00600c00601000600600600800c00700700600800800700700700800700a00700900700700700700800800800700700600e00700700800900700700600800b00c04f00b00600b00700600500500600400100600700600700900700700700700700b00700814410600710400700700c00c00d00600700700700d01700900700c00c00600500500c04400600700600900800c00600800700800800900c0070070070080070060080080090070070070070070070070080060 else (if j<4 then 0x3b2321d90a2377e5ea5214b3e266c217a9a2669e266c65e85a11bfa02fb60ecc20ed76031ee11c26589f649d9214b1a589da0edf258abe0007a0ecda032121d9b2589e21d91e0ed0240fda5e8560ec9214b7e05f0211c4611c1a0ecb61d8da2081a05ede0009a05f3e58aaa0ed0e1d8fe11c02589d2000760009e1d90602fda0ecdf6e09b0bcd548692e33a6197a8c926631d30cc980f8bdca5d1d2daa967d8b0f656ef2ac414f80a476513627fd93a70982e4a67247e11e088c02449c2160905487fbc3e821e888edc0747238ae1b710d67467d83276187e0bea85aea2bc515438a41c4eb22607123488c144316203e0f87876e8399e1afc0c8f05efc2e3215890a0284afc22760fea076983464161c097403f481a4c0a4e034900f80000000800800800700710500800700700705400700700704500700700704500700700f00700804f0070070060450070070540070060450070060450070070080060080480060070c600900804b00604604604500718564800700700700700700900700700804b00700700704b00700604500604500700600700700d00600700800700604800700600700704600604500700700800700704800700604800604500704b00704504500700600700700700c00900904604400700700700800900700700c04800700a00600804b00600804b00600704500600604b006045006045006008007 else 0x81a2d2326e10af18a42a283ec9d42d1afed797ac0f3718a5630d36c36e3539d6d1d82c5df6c6e023042ea26d718a46d1af62c52ec4672c3ec6c65cf390ea6a56b56a430cd025ba02a272aa2802217ea58ac2589ea1d90edd84eb1af30ce0a703e75a05b0cceaa859f59896b22ce3332e3237b21ea2a856f1e796a856a6d497598930a47236aaaab4e6a857aa859b5c7c2e36bea8d5aabca31e7723332ae369a72332e366ee3e570ce175cfa35d782a8d575987632b9ac786a323bee3e9afb17e6d46aa953632b4e323770d3b31e792a85963530a6d49ae65c309db2b1aee333375a0566dc4a6d4775989a6e43309c8e6dc4f5987232372b53266dc5ac072ea5652e0f3a6dc5e6dc63598a2a85a31b856a562a32b86e3ea66a532333422fc135695ae0f5acf366e3e5e32bcec6792c07322fc3a3728ae4e2f09dbf571166a52b5715a2f42a323cb1c016b796b1b852c072756953569571c05acecb2a5e166ec12323c6a56562f45a6a5562fc0a04f5207f6a5a92a13ce245e6a54aae0201242f2a19b3a07e763d082199ce19b5e05072199da19a3a13b36256ce16d1213b7219c82199ae4bcc62592e5a92e199f61f84e636f201fd616a6e16a6a10c3613b4a2276e228aa4bd162279213b0a5a90610c121f836237762083a11c4e237860ed0a3e2ee0005220842266b66179649e6a0ed6a17a9e030ce5b91611c2a0ecca52b56))) else (if j<7 then (if j<6 then 0xc9e70b9a35ac2f0426fe772e65d6e65af5cf9635abeabc963627ee65baab4baabc9aef34f216d6ab4da70b8aab4e2703b75cf9efb1727136f5c7d2ab4d6e65b2703aa36272703be352b2ec40e71372703ae70b9e3627b5c7defb16b5c7bae65befb04f5df5f5cf9b5d77a7137a3529aecc12ac45afb076abc7b2168e70b7b14e12c2312e6f063528b00ef235a76f23d35cf76ecc163625a7038eb8d6eb8c4f115ced09a6d91ced89e6abc775d74ee7e9f5c7935cf735c78eab48b5c796ec43236256fb19b01eb2abc72ab496fe796ef372fb07b00ef6ed3f271356fb072f22aeec436fb857016d6ddfeb541b6d22fade032ddfbf1c9d6d523add97e2d48ec3692c65d6d2adec3e9ec9d1ed815addfb2a36cb190b22ccb318a6ad895ed22d62cd3267db3541b230d46c6ddea2eae2ccb6c65d35699e30bce2f43ec5dcaa563b56982a5662a6dce3434b189122f4823040e6760ea270ee0f22e0f1ee0742c0736e0f6753a12d1acf5693e2f442675eedd80ea26ef188f230bf2e078a2c512304122fc66675f3539f31b89a67612c5dce6ec66a2836c075aa561753b32b816ec2eb2c36dad4e0ae0792d525aa26cf1420f1b986c1712c3eb630d12e108ae087e675cf10af2e08bac37062fd86d234a30bc71b9bb539cec5deec0f022f492d1af22f5a2675caa26ca3040ac4696c5df2c0f3add82f53b566762ea28562fdaadd956d else 0xe627e0e1045a1f05a5a9d23c8ce017d22500a5d912162b65d1a6017f61f052165325ffea1f2f21047e5ffd23f84e27e366376e191ee0769a21f6a24eea27e5a16d6a16d52162d621f8e104161047a16b120472e133be21fb21339213396542ca21f8662f0e04776104365ffae134ae27e565a19625106104565a1260184204752220ee133ba1043a1337262f12220ca24f362514e104321336e10476077ae1f06e018165a17b44eee19cbb4ae7e93baa93ba6cb0b632632caf96f233eef402eccaaf3546ec702f2e8af26aaed02ef04e6ed5a6fc0eeef88aef542efd270298eefd02ec846ef766f0bceec4c6f2b22fb23efc8aaef3feeccceec4bf00f5aec4ceb1ce70a54701f22f2eb2ec82ef32e2ed462ec49eb540afb0db0ad2afb436b1bc6f2c1eb4c26f52aaf2afef626703ee6f03a2ec5bf03ee2ec5b6f2316ef4fb09e7eeccaef26aef234eb1bcafb9deefcdeecc76ef3da67da6c368ac758718a9aa27fa2c5f26b5f6c6daaa27fea464753bbec2f02d1b4b18b96d79c268d66dd8f2d4a5ad2acac0f5f53b22a2ea6c368753b52c3e8ec0f5ac5e3ec65cb18a526b5fac173a2c672dd9735c7db5c7d6ab4aee6de6703daabc8eac473216d2abc8ac4052fb83235a9ee760e36aa75c7b6ab4b6703b2352e2c79aec788ec524700ff3216b23626aac4a3216b75c7b236aa235a9aab4de35306e65feab4bee759f216feab) else (if j<8 then 0xa5999612b8e246f615afe0fc565996e217ca1e8920101206e6a6273203f725f7f20101612b920fc525a182031f258b16030d258b223e2f20edf6030b603216030fa2096339216d8b3f2e5273908e1baf73c1672d5272a466ef4d6fe236fdff7010575d2d6f22f6b25f35c9caf1172fb1d6b5412b24d2ec476ee4730b2c6ecc56f0c6f00f6700f36ef4d2fb8cab24cefb0b6c0806ced7afe26b12b23011aaec596ef3b6ef5f2f2adaf037300f6afb1d2fb89b0a4c6a5de709ce2b8bf31b9562f402cfbe2cf3b6d1b9309e02ba8ca6a6322fbe356a92a560712a971b96f56a32cebda3444ec0fa30fc7ac46b70fb571b99312a9ab71a6b2af6c177eb798b56a6ecf3bac077a6a506c07762d4b3541da2dc9267dd2ddfe22d4bb1893f1899268da23045edd84230486a6642304422cceedd83f1895e30446ddfeee1762de036dd84a2ccd22ccde2dcae2d4b6304622c55eddfd267dd62c546a2ed22c53f541d668d9f190d62cd362d4bf3c3a73940e1ce172a6f3364ca1ccf72e6473c2ab2a5d34dcaece6ff391ee1cbd72a4434e452c621af369b3c3f34ae5747f3a19ddb44eaa88597598aac3f1632b8a84ebe942af5998294296971d75ca2b44f1276332769e616d7a1755a76a0e9995f44db69993a9995a999367a17344df744eba99b7f575eefea7684f734b00a16d5699962e07d69993e93ada969f759aa2323ce16b16601 else (if j<9 then 0xfdfd6c18ef5d09afb1bec5ea6b8352d7a2af22aaecc36c17cf00f1aefb4afb87f00f170103aef4bf5d093016faac576ef39afb09af22daf23f6ecc3aec45aef366fb87a0107a5330a1e8564a54e591661e8821e87e5f8020105e0fc9e0666a59192104aa1e902010825999e152ce26e6e040b6166ae2180a23f2e095ca0668a18a82166b2007ee1e092591b60188e5c0a63c15e1e87a0fc3a5330e105ee5c9ba5c9be1e08a1e06661f2615ade5f00a5c0c65c0ae5f7fe599a60186a165920fc964a55253312247f64178a0f42e008320fc6220fa23b8e64a5760186e12c02152ca5918a6275e5f006152d2037460fc5e23f0e1e06e217ba15b02010565f012218061e0ae246fa0f4761e0b620fca0f47200836599a2a95170ce2f5a036a8d36c64570a49a3234ad2b46323aee6f0afb082b424233312e364aa8d32b427309ddad89c304df30cd0eb22f23330a3529eb8c2ae37be6d44b09cb6323535a03303e3709cb3046170d3d66d45309cbb03e32a854eb1b163234e35be66dc46c3f06c66630a496b1b1309dce00fce5f7ea217b6246f2217f23c11221f9e277263f04e12bb6217f64ad2e1e84e1e876218c6105ea104ca53af2163e22764e246ca2760a10cb21e8726272a12bb25c9aa03f4e24f265a1aa44eae15ab20408e0fc0215ada5999a247e6104a644eaa5d1be5c9a60402653aee217ce0186615aaa0fc5a1e86 else 0xddd69f7daae41a67df62cd1b541fb199222ccf6de7de2cd02de0022cd4ede82ede01b1911b5421aa2f0267dfb190fea2f06de04ea2ef6685db54a2354223199462d522de822de0222d547190fa2cd1668db62ccfade016ddff6123da0085a589b6039ce0085e3eace2373a0f4ea1e0e249e660004e589ee21046589ce1240a49d8e52b320f4aa52b3623f5a26f160670e0961a17a964fbce11c1252b0e6177a1d8ba1242e49d760f50e2376e1240600122589f205eca49d7a5b8f214ad2183f626eca3b95a02fd60ecd6589be14b0a0f4e20ec565e83623732207fe14b7a1e0da0f49a11c160ec8e14ace11b9e5898e02fd2589ba008a615362000720379a58aa60086205f3a00096123e2237360f4a22101a1d8f20ecb2123d6210120f4561e0a226eb63b93a20ffa5f02211ba64cca66176a02f420108e23f1a12c0e182764a58617a061e9065b8ee14aee533161535a06eee17a2e1e0d60961618a864fbca276aa12be20f482010620fca25b8ea40fae4a5560108a0fcc612c0614aca207ee0379649d4a0f496007f2591ba5e82a5c0b218cf60f4de1237e52b0a3b95612c0a1e09e3c162037b6207ea5f01e207c261f5a0f47e152d61535e589ae0f4365898a1e0f602f662372e591be5b8c60671a1e07600876008565f01a0f47a591c2010861e0ba0f4b60083b01036ef36afb0a270c9ae66bb061d2b36d2fe7bac1112)))) else (if j<15 then (if j<12 then (if j<11 then 0x702d2bee2dc8a2c52353a5aa2ece6762230432c5dd267dce30436e171e2d4ae2c53753a3753a1b188fa304271b8a62c51ea271aa26fb1891b1895a304222c532dd8326761a675fa3041f2d91210cd70ce4eb18770cd2eb134f04662c027703e52b146ea8666e698ec5e7eb7b76f6a2ab1b32c179f59a975ca030cc42b1b6359a9303e7f0a4e309cd30cc1233426c07e6b524ec305f09deec5e7ab1b2eb2b6ab1352b23130ce2ac04b709cd70a4beb7816b4296a8e5235bc35996ea86970cc1703e57599aec5e82b8356334366e402c0fcb0d3fab43b70cd3a32346b43bf09cdb599770cd0ac665b03e5ab4a4709dcb5a152c17aab1b3b0a4bab4266b2316c0fc6b1b3759a9ac0f9759abea87bf12a92a572ac00af1b94b56b52ba13eb89b318c4ac2f1b1bab356bb2bffe2b2b42b5a2ececeeb71feba97312b12c2f12f69aec076f0fb523456e33c26b2af356a2ad1c7abff92c000f56a4acf3aec0773189ea676e66b5e6cec071ba562c5eac5e0acfb9353aeb56b7aba142cf40b132ca6b5eaa27e756b7eba94f12ac6676eab8aaea27eab720356b56c07a31bad6a280ac173318a0b53b0ac0f52e08b6a26c6d1ae6c3eb2d79ead1b6a33da6dd92ecebdebb0aad4a2ab816abc0bb12a9ec173753b2f56a62a282e3458ac4692c5de6b71dec078318a2ec2ea6c2f26c0f5630d0ac6b3673322391e6f2ff72462350adaaebcae else 0x922cd52de8320f4d2b1b5b0cc3703e7b59ab35a26eb2b5f0a5070cd530a05321a6b0d41af528b0465ab2336b16370cc670a4db0ce72b1bab59aaeb1b56b137309e12b7a22b238ab723eb1376b527350ade9f7e2399ea399e69f7de399e35f71eae426ae41eae4231ba9356b8eb2b36cebf6b52d2cf3f6a584ab452b0ceaab5a76c07970fb7756b6b56c8eb2b16b238eb5a52ced36b13ce33d46cebf2cf3d6bffdebffb356b4abffdac07b6bffb6c372e2f426c3ee309cc2c783356a7ad5a62a5e06c4e9ec95aee3fcac07562fbef5690e3430a324ea33b2b12a72c95b2c75fa2fc071bff2c3f0ea5777599e6b2ad2e0f07570f2cf396c46ba6ad0710316a560f1b97a6acf2b798ec3f12a5df2c0752b71b32d3af2d3f73ef833bff33ef57303133cfb33c0673c0133ef37302f33bff73c05b3ef33303172e3e33ef773ef5b2dbdb3f7173c7d73c01b2a4ff4e35a8dc4ee9d532d44e8dc3339103361734db9f2a4db2754f361932b44ef37d2732f6732fab2df2742ae391bab1d12c0953246123824229e0eece1341e92b554e389d6381f6e94ce1b16281f3281f2e389ceb4e86382130d806b1d0f0a68ee9512e953f2e8d264e8e646ba6566f27f122ad6f192cf1c44715a1a969e6b7b56887aec679687da75420b0a4ca2cce62ccc2a2f0ac078a68da60f48a5a166303fea26f668d8b569a667636dd836a36ae685af539faa2) else (if j<13 then 0x33c11b3bfcf2d4f32d4ff3c1333c13b3ef0f2d4f6971c693c16324ef362d33da6b276b73629b362b3391ff2750f3614e8dc0f2a5fb2754b2a5bedd96e58b2f44ee718a6f2d43f4db9b390d74db767efea7f01b4db93390d34db732a4be7efef398974e357390b32a4b72a49b2a46b3c06b2dc229135673ab342656742b273adb161965625264e9e64e9b159b32e7b255a72b6b56da8ba295b6b6b2e46e32cc45b275bf27d0e9c89f3617629deee9d2f2810b4eb3b361b68dc372759b361a32755b2b4733619b27572aebdaaf3b35fee35fedeaebe29ff9aaebdf5129b5fedaa077aa0776c82d6af3bb606c360ea3606beaf3deaf3b7606ba1a4629f7baae3fa74ae6ae3ff5f6fa73ade73ae29ff9743df35fed6aebd751296c73169ff8e391bef37d6732fe73302aebcf5f6f750ab6c71f6ae3ee9f7ae389def36b6c12575f6f350ab31998eda8a6f796ec939a793cf486ef3c3aab235ab237b0cc5aa88aef369709d1eb1ba709d1b0cd9ab42f6fea72b4bdef5286b43faf62430ace309f56fc0d2b441f0cd7ab2362b451759baab42d2b42db0ce970a0770a61eb139ab1b76b139eb2386ecc33010335d1b6ec4875c9d6f1952f6b735c9dac080ac5ea2b576eef3bef6a4eb5772b7b73010675c8ab01062b2b8efb8a2ec56eef4e300f3ef034f00f12ec44eb336efdfd2fb092ec47efb0befb1ae85e56a56465a9b2942be104 else (if j<14 then 0xb2cd2381faf36b2b2612389da391b2c6a1638222e95faea54ef2ed75f71638a029f7d6ed5f6ae4172a5f7362af569b296a2285e2f56b6284e7ae07b354a8ecbc67276ba8dc132792f27697362bf2756f24616f2ed2b24f2b837273316c1132ed5f2389fecbd12382370d6e638a1b0a68ae953747f76c645a793f347e0b47f13278029d152c407f284cf2b5e7362e327d734b41b4ac5f4ac3a7624f47d4344db27a14f44dd333256b24ef0ae6ef052ee951a389fb484d73c06e791734851b4ac5347d1a7c0b27916a7916f47d1347d174b4174ad7e9990f44d8e7620a7624a8accedd99284fe356a6693bba88e6756cef3937285677369f6010965f026942bade856018766dc66fc0d7598868569ade196aebe6e9506b24ff369a35f706c191ec17fe7330727dab379ab27daf3697b3699b2856327d3b28ed32e0f2db89f286f32dfd255a6a295df19aae295db54baecbc9acbc6ae9d26e9d2a3824a38a4b5f712ece1750ad34b3f3484b347e3abb29a85e5b09cc71890688d9e5a1aea27060f4ae589c7275d2b25fa9a8f69a11a76a169a117455965a9fb455ba70ba6e65c6352a217a4661786abca677262fc8da76a370a55a76a3a87dd34ac6284e8e63772b7a125f36296a1296a1693aaf27d129d05b284f33695b2758673be238a0aae42b2759f275ca9d837361df361bf2757f275cf2b4a327d1736957303ef2d3872d4d else 0xc89a8c1459ea8af4177042ece8732f0e65d140a019500151882c70058501dac03b3402a30077400ed6000480024052384696085ca10d4d21cd0a399f157321c2241abc8acc34e3668da8d1b55a36ab06db00e1b51c368b1ae0ee5c1da78130da3b8e04c32334985f3101bf5c1a638c71d18e280d460735486c2f1b5b2cd39837128de7814dee2a3b435f386ddd1b51038049f608098267f1953a089fdf12874c50f28fe88016752b4a2390c437088157e2802a50052a0080157da451a48a32914403b11076210ec40a26c01579158da2b1b2563401d8903b1133ae00000800008b1300001434f1c69e32a5d04d581231800004801f801b9002f40012d8020a763eafdf8407e580dca007f400805ff2b18f5530708ec5204b7e0a2cd58981121107c2cb5bbc1d9103b10005e8a5c715c6a4b8c29708900048076200000327df2b23cf0ad4eeccf688e6a94272971b288572f2816edcb6f26f6ed4d70d0230cf070a56b0cf03285d32d7f3191af1bc671bc63191ab1bb471bb43543cf57547542af56d6756d63543cb57427542ab56c4756c432a7172d7ab2d7ae172b6f2812c17f2edcb2b2bb2c1012ed4d2f26f21437ec0832b1bf2eccf218cfaf64bb47e2f192cb1c326da91e99a7f5ca067626f44d97276f2b553ac027a35bea771cf45572b1bef0d0270a56e1141341ec27331af2ff2c1912391de0867341e9aeddd273aca))) else (if j<18 then (if j<16 then 0x34c2161429bc8ca940aa083c1463e27c602cd2e2f83841827028b8940aa083c146400b727c602cd8ed602f8a9e22694069a1464000c07c602c83c1468b67c602cd2e43aa6a2c43823f8d145d4742cbec86b6e1f23542705028e66e0058a9c354270b6e4da966056ce8a04354180cb62708b6964842a967fe03e6a08426185007d003e6a04386483e211230ea2eaa2c84a6213e9bc246262bae7643807b06b88a6b1e1d4382b6a7d06d8982c36c1c436740b1ea8ea602b8216110ae09bc60ca2cb6ac0ebfebecbdcbd4bd0bcabc2bae47a3b0b6ab1e13ea9a1d427234a2424e46d894cb5c1c24362b834a216b32ae0a8e9bc60ca60a2ca0434a9bc26270088894c34a2305b44c46b88888503fe17e6c079001a3fa7562401dc09c6c06983fe75621a09c6c069868e6663fa62821a0e21dc5ce4cc000c000a5a85a25945844ac4a44a057056655854653c37e2e82b627c21c1da1ca2b64100ea21c1da0904fe4ac4a44a047443440e37e2f40ea17c2b627c21c1da0a000800060002080008000616810609003c040400040002020000001c81c016810609003cec479d8893b1001d8920384002408048000872010e001f8803f0001b00090400fc8df087d8560014800288db187d85cfdf806973201dd3b10037d4035f5038640e78a0e2d509d70d2ed1a5c8850c81c830e24d165940cc8c18912a7415170a1afac186d251e549f else (if j<17 then 0x7209e89ac78216604a1c34c2ac50489a538da2d64a303161446042723e29bc2ac3f8384138b726d279800e3f83846d27b40421443e45b86e879800ed8e144a865ea41479800e34c1383e46ba7b40183683ec138b786ba79800e3ec3686ba7b40182accb6a1c13860428409e89a68ae8cd96138218604a1c9c22ac89a0016ef853eedc44447e1386043143ec9c22ac1423e45b86ba79800e1423e46ba7de018c2ed423ec6ba79800ecb6142604a1c2849d82ac09e89ab783e41385b86d279800e1383e46d27b4042d42138b786d279800e442668138cb69c294e8eec2e3e45b800e6e8798da0b42a34766a8ec8a35c2c613821662a3e4276b64cbe75821e3b21382648ec98ce2283eae8138b7879800eaf6138cbe1083f82645d40c2e10e02df4de2dccc0abecbd4e50a86b641440e62645b800e001400125aa5a4eccec64a2eb8eb2ea4e981440e6264b645b8e821388008ea98a05ae10e22df4e68e60bd6e56e50e4e83eb641382645b800e47c758138cbe43a0e63e421e2642bab645b8e22e30ae813883e79800ee2413883eb647b2040e10e02df4de2dcec0abf0c4ca86264b645b800e54853a24a9bc5d40ae4be39c7402161869bc7048e89880010cc6ab46183e22f836ec8821eae61849bc5dc000edc6cc684231235cd903e2248a969e65da34a2304c46b8888dbea64310b3422694069ad8ed622f8a9e22694069ad96 else 0x6034c4e694234c3ee1425e4b606c67a002483634cb606c67a001c3eeb6034c6c67a002443c652d4234c234a86142a58b60288942ea8aa4448a581e214285a2883eeb609e8c2e836b746c67a001cc2eedc3eeb746c67a005ec2ee348366ce7e401cb748366c67a001cf16f9ad30a8643c486652d42b745e0da4d161f6ab8a6e34c142234114286b84942001ce0ce2054034c2ea14274ca6c1f49420c06e7cc1ef7450689a94234c1420ec7e203489a942ce8e62f6af62f5ef5ac2ed426408362cab8461a0eca36286e7ce34edc4844187e2034e0cc2e690d422180ec61a836dfece8f50c00c2ee7c640d425e034cc682284e68ca968b34c8c22816cb740c4968354270b844da96670605cf4248231a8424160f45deb607d054a48084239eafac68b4416a7405deb607e0c344466484025dea2eaa2a620f4262b6004c001ac36f3ab1ea9a0f4c68ae060c2b87e035c1387b40186ba8b894036e1443e26ba7c80183681383ec6ba7b401883c2fc2181382626b488600185acaf8318138ab66042183b83ec9c22ac1423e46ba7c8018bb283c2fc21e18a2626b4886ae63b65dc3ec7c86ba01823214226209e6b4886f2af1483c2322622fc6b488635c1382186ba8f0986c782ac34c2166049bca1c4be89a68aa30a646042182ac3e235c4be34c1423e26ba7de01836e1443e26ba79800e1443e236e6ba8020182accb6a1c1426042)) else (if j<19 then 0x8aba80a930014fc6d1ab48a70358930014b200ecb7c5ec0a87bc026b2034e7bc9500266403becfab24158b7c9500261a3ee84d98b24158b7c9500262a4828480048104600462c440e440044e9c578f90fb01bcd3242a640d40d86cfab200e42004200401a3c1a3b0101bcb24d86cfa42a6402e3e2a3e2c3e283e0e3e003edc1002fc6586fb8568ff6edef74428118cfab4684835ede4a06f52fe8edef74b24d98fc6b200a8808064003ce84b2485ed86cfa2a3a283a003ad86cfab20fd02202720ca8f298efb4a261523fa2ba1dc0c86eafdaeb01ba2c03a2a262784dc6ea2634eb0a264282c03a24dcfdabdceb04280f42789d84dcf8efcaf183fa2ba1dc5ceb780b07e6152b785ce0b07e600380036fcafb4eb0576f8ed30e981ba474cd24346561e2e243022301c301e3020261e321c321a26003418260e3216300e300032142612300030002ee58e52eb4bc6f0031e3bc75a16e002c0e2a0e28002a002810261024002600240e2200220020eb4efebc454e574fa8fae31c3ba75a16ef7e0ee24c2645088cc9362ead1874c0ee89e93656454cfa6e9a1c46542fe370da8768152cd0116220da630622818c0ec8b89841464020fcb720c680606234c14289a9426c67a002434c1423ee5e4b606c67a0024001ec2ee348366ce7c801c16c85c3eeb740606c67a0d508366ce7e401c34c3eeb606c67a0024c681e2244aa4a58b else (if j<20 then 0x1706ec88e93001413e0de09279001488e93013e0de0aa79001488e930c346ec88e93001434e0de7bc0144d288e93035e0de88e93050a80e014d40362b6a4b479a930004fd2cfe36288e930014cfa1540de26209201488e930cfa0de35e88e930014f1c21a0de2620aa88e9300ecb6e0904b479a950004cfe34e8f49500263a4d400e2b6e4b479a93a004e725c8d40b6e4b479a004e72cfa75c15464021a8a093a2fe360ae2b207341522ae3e81fab6a5d66de7e85d60de3e8b6a0a04b47900043244e78f90ea0f74daacfeb20734170d682ae3e85d60de09279001a8ba944fccd66b6a8403e82f4790734cfab20ae21523e82361f8b6a5bc09c6c03e80deb6a0904b479a004ff702aae2b207343e83607e835ed400deb6a4b479a944004ea102a734cfab20afc8483e835e6c0e785d6d404b479a004cfa16a0de2780928ba9440e262cb945bc0904b479a004e300ec83e4b479a004e78d405bc4b479a00474035e6c08a093a3033020e7273461c404b6e5c880cfbcf1ac8e0cc8a093a47613e11ab962f499079074022435e6c08a093a734370cfe2360e28a093ae7283eb6e4b479a004e724045c8b6e4d27bc066ea0cfe7343a48a093ad40b6e5c84b479a004eaad3244c75c1548a093afba3e8d52b6a8485bc35e6c0e30ede4d2fcc7900a0848cfe3e873435e6c00de2789ea8ba94409256a44acfe7343704b479a004fc635 else 0x80052c32f287306b87b08a6c32cd4ac05fac5ca50acc730c5c4527ee488d542ceaa6b9876aa2412024e1e6f02f922f650c8fa96ce1659aa3a37e2e811eb4cabe2b627c21c1daa508622fa388b4a41ca389ee710dc8dacd54322386aa61e6afea24c9011c9ecd1cadc73c450d3e344d88b2213ca4a6020f8c5aa1825c210b8a1d22a6d8861e2a6d3e360b2213ca180f8c5a25c2101d2598d88b2213cd3ec5aa2825c2101d22a613c2e2c5a796894954005066aabc13ca4c61ec5aa18210b8a1e42cc2e213cc5a79689495413cc5a2e2796894954fc0c30c6a2e2796894954d882a6d3e344b2213ca220f8c5a25c2101d242c65836013cc5a25c2108d09465964af044d88b222a613cc5ad3e2101d236013cc5a7ac8a294642c13cd3ec5a25c2101d294613cc5a7ac8a296a54303844e13c658c5a2101e496a13c6ee7ac8a20a4f59034d34f34bb4d88602d3e300356b2273c13ca28004e564d34f34bb0a8832035aa4c60273c13ca18e3af8474e6d87ec95af82f0c70e8bc7ea95af80f0c70c8bc7f695a37274a70a7ca8f613c0ec09079001a89492613e0e20a279001a89492613e1002e879089492613c0ec09079001a8ce9260e22140a28ce926004c364a344a284a004a09c4cc6c0698ead02a8603704cc6deaea13c6544122feb785ce6deaea656d6a7086a434e0de7bc0144d288e93013e0de0a079000488e930362cfe))))) else (if j<32 then (if j<26 then (if j<23 then (if j<22 then 0x44352d7e1381087a488c9340129c6d7ecfc13822a28008e9348fce6ec0d060bf2d7ecfcace13872e1fc2382a8352e08ce49fcc09066c02bdec16e88d3af36ace138d445e2d7ecfc138280600a1e5ce08e06a88ce88f70ed6d7e736138ace2a87a488ce08e1cce4df29fd048e69067018fd8c16f8ed36138600838b9adfcc30572ed6c702ee7a488c005e3a5c385c005c105a005a53b03c3441389340123c58005800561a541383529340121382e26b479c886c30ed62e26b479c8863a5438540054adc72e13834472e6b87b0880ace3485c06e0880068e08e1cce4def048e6901900ce60f641c6f36ace34814c22a62e0f2a3c260d7e736ace2a834881488083a7502d03545c07b6880e08e1cdfcce4deeddc9fcdcd048e68c0907105f018becfd907a2c214c0f2b6c9cec0d067061022e7ed7eace72ea722a8aced7e2a836a7b68d2fc0292b7e454ed6f707147b688cce4fc0ed6f9c6007b68d2582d7eace72e344d7e65c736ace5c038ae08e1cdeefc4c16554ace736e8ed7eace72ed7e34674a5c66b87b08a634674e6b278c994e08e1ea12346acc15aa4e27e5fa3f05c602ecb0acca925faa4ea123f03465c602ee7ea4ea925fa4bc02e3c26b278c87ae0815a27ea925fa5ee02e5fe87a78c65ac7087a78c8125fa3984bcc46acc6c4794884e08e1ece4dee9fd04cfc4fe4e3cacc9d4c447a88a46c44bc7f06c46e67a8e else 0xcacd82b28dd108eec8ed4c50cacd8064ee0ae1cdfcce2deeddc9fedcd048f4afc2c16554ee0f0ac39082ed4cb4d80660b289badfcfc25ba7327cc8d8cacd803900943487426bc87a9329ff048348190a48b7e6bc932326b18a483486bc932dfcf4a350c989ba5b678c87a62430435078c87af10f94d38efaf38bb665e832d48d9ab18ad4630a48403c006adfcf4abfc55af10efaf94d38ee6f3866cd48a48a486ae4b25fa4b2794884e0e0e427ab18acc044ec0c3e5fead6794884c16554f8648aad6f4af24f764587948840068d9a65eb18ad4b3638e6ae6ae60c3465b2b664e87ea000e08e1edeee68e6503e34613e0f0922000d0634687c922000cb2d0237487c922000e2ec36caad80cf8922000e08e1ece2dee9fd04cfc2fe4e2ef0e922c3ccaad8074496e716c4ecaad80d80caa8443442e272e1389c66b479c880ace2a834472e1385e26b87b08808443522e2ace1389c66b479c88672eace1383526d47d28d6736c962a836ad7eace1380f660a9c65e27a488c13808e6b499679c886736138ace36a6d47b68b41382e26b479c886006600643e62006200600a66b479c886c30f7083a6e27a488cdfcfc0c30ed6c6a2e279c886ace45665c2ec344d7ecfc72e138c9460a122238a1e2802a85c08feace42e65ad442ec344d7ecfcb1c72e138a5022a10a60a1fe294a1e40a9c6d7ecfcace72e138a5060aa1e2ec2a83) else (if j<24 then 0xf4d92b7e2e87a692afc04262e87a692afc07a60b292b044eb6d8aa662ec3446224c2d9276ed5885416300509d044ea6c2256cd007521604c234674eb626d87ec922cc03464ce9220083487428806f0998ff4d7eacecc0212a2034888057c83a73acf8caa200a203502aa266b4ea9c4069bab62e1cdfcdeeddcdcd048f4b05ebeb00ce5ae55096350c6014ccb29ba2125bab62ebeff4602d02cb2a202123508803aacf826e750caa83a212a209ce880e08dfcceaddcf4ac08bfa57a14c21226e9ce880e7ed7ecc0938008e90cb2b624ec938008caab7a37a4ea93800826ed444ee938008e86aced7ecb23288d4aced7ecaa1e8b7a83a36a7442f26c293ee8af7083a73acaa2b08d4e08e1cdfcce6e68c0906905f01cbfaf04572f70174b62b7a9d06be3444ce92201ecb2b623564ce92201ecaa3784ce92201ee08e1cdeefe4126b9e92201eebecb2d7ed02b62ace3a8eceebec38caa43ecf8b622aa9bae08e1cdfcce6deeddc9fcdcd048f4a124266b625ba9bae82cb24ec06ccaa99c4ea72e93e6c234474a6b87ca87cc167426f088a93c3486205b250e88a006e1cdef038348172cac0f093c006d82cac34893c88a006d80a3e350d10b28cb4ac24065b2006d80cb437693c88a006e0adfcddcc081720f05d888a007044cacd8234487c000db0a2435687c000c36cb4d8086487c000e0afc228ab2e00099b044ea6c16ec0ee else (if j<25 then 0x1cccba60eb22746140d3e1d8b689f21402f06c8796956462acba3f4746148a5c5fca182b45b01d8b689be1922f07966c89241482f06c8796956c422f06c87929570445fc4b659e6507461408903447386ae78c87a9283444b26ae794884928acc14a0e45ba0ce88479400a5fa3564b2794884b1c14aa5428cb680949246ae00aa5438e4d46ae928b1cacc14a40a25eb800946ae00ae0ee1cdf2e6abeaacc14a5fa102296ba000aad41569da5b00966f27d4898e0ee1c554c2ee92c16a54030924ce6f76ad41560e08325c27d4898dfcbd8e74ee2fd4f2c57e6448dc00a006e4438c24e7459d0beee2e3ef7a738b1cad82d220302cb1cad838c6d47d302cb1cad83c46e2818f7a738b1cad8d5a6140e084a5c27ae42ed444c099e00aec2b041d83ac6d47d309084a2b036c6e27aee18e1cdfcdf2ddedcee6ac0905cbea16412828cb680310684721766140e0a7425ed5a84a660300b1cad83564238c7a0e0738b1cad8378e74644ad88dc00a590d8aa882ec344a4a3ea72e162a105d0b669c8f58d3ea103003566025d0b669ba4c22e813e7a68da92a1a6ce06cc8a523eaa1003669c642602a1032a3a8d00ada7521609ba8be006d0a0a52408a88a1003669cada752160602a109ba0b48be13e2e87a68da92b0670b04a6591028e2ed8a9c90730b4c070a4f70a10d3e4c2e2ed922e87a692b01d0aec050a6f70d00d9c642a103 else 0xc26be79287e3442ec1406b887c796924ad83441405b00006b87ca87ccac3480e093c4b888a00634814e88a0067966c8924cac3485b04b888a00614e0d26c879200693ccb40e03765b24f088a00614e2f06c879693c344cac10200095c4b687c3445fc0e05b04b680487c00028a0944b687c924000cac3445b04b687c000cb40e025e5c287c0d04d6000a243564d687c000cb40e03784d687c000e0ae1cdfcdeeddcdcce6ac0905cbeb04014012c5f2000364cac0e025e4b88909700108663645b04b80107cc890caca763644b897001037c8560e05b04b887e792010cac0e037c5b04b8904010e0ae1cdfcdeeddcdcce6ac0905cbeb03814e1025b0010b021480e05ba08c79203087eed4cb40e025e2aa9ba4f0890dfc7321485ba2e47cc890e0adfcddcc08ed414e0e087e06ed08390d80140cac0e025e95c9020721405fc0e05b009400a79287ed80738b1ccaca8ac7c0e01de39095ce0ae1cdfcdf0ddedcee6ac0905cbea140298b705b000a7321485fc0e05b008c79287ed80d08b28746148caca8ac7c0e025e64e1d89be5b0dfc7321482e45b081a898ce2c428565fc0e09be5b079287edfced47321482e479287ea4a8462ec344a185fc5b0b669be4b6cbaa5c60e4d60706a6482acba77014ea5c5fca88a182b45b09be624d1e7461486509ba89014e2f06c87969570670b1028e2ea4a5fc8462b45b09be4b60070fae))) else (if j<29 then (if j<27 then 0x723aa1d625aa143f2e00ceaf4b068bfa570f96f72cf613ab26aa81d625aa203f2c204ce92201eb1a3666b092c028c204f2948028c38caaa8c834c5ecf6b1a2aae12e00ceade0a02f4afe6f7212eb1a5d292c6b0b386f47e725e727c567a56785676747402720270026e746c026a02680266766476627660565e745c025a025802567654760276525650764e7600764c564a743e7400743c720072de6a090f2dd30530eec130750b70630250aabe507f0eb0130e90e4bdaf6cb5ee5cf670e0bcd0dd0db0990d70d50d10cd0cb0c70c30c05fc25cc5a5b02102a60984b6890650a1035660225cc5a5d02102a64c28902e213e6b479688692acbaa9460e140a520f83eac62a105d0250b661d22a6a4a25c5fcc5aa105b0210b681d22a60984b70b0e2ea4a5fcc628465b02221d22a64b70a4a10d3ec5a25c210b681d22a64c22e21406b479287e92a140c622e279688692ad00a943f41386425fcc5aa105b0210b681d82b4148c5a2e279688692afc0c30c6a2e279287e92aa225fc25cc5a5b02102a60984b68902a6622c5a2103564c2890d588541400f8c62b661d22a681c138cb825c0120988989242a6d3e5fcc5aa222101d23524b613808e6be79287e924cb81d2138c6226c222b700b692414009e6be79287e946cd6426140c5a210946898c306be79287e9469be13808e6be79287e924642138cb8c5a210898924c308385 else (if j<28 then 0xd4c2bec48c14e2eb3cad23f69cca162fa5c46e4ad2672a16c643ce2b25c49cc90afcecb8ad2c64646a982b25c4d4c9cc0078636198c663cc7aa8970a8af0c7e18eccaa982be662d4c9d2b2ac64a5aa16ad22b20b8ad2c642b237c7d88c0cb8b2ac64646274ad22b215cf44aee15e7d88c0dfe3722f67480e87b88aa6060e83724d07b88e06063a05147aa896ee8c729f46060e84de8208e00e82f65127d68aad94a56ad2cc2aaa6060e8a1630a358d94cc26060e8a163083ca896f12d94b3a3c8ad2cc2aaa6060e8670a16868e26cf0dd5054f4f01f014f3c1966060e86465c4c666060e82b036c9c47aa896e0ece6de8a0af4f076be61946060e89c45b6896d9ead49d20e88327f28b06161303947b89084d06163b47b88de4d06163927b84d07b88aa4d0e80f7681e8de4dedfefd6f247487d68aa7d68aa4de30635aadac7413a9ca7be8a8802e8020692c3aff8ed8f72aeca6863423a2681ecb86440330858cd8c6022c13a2d40eaa322685b68a8ff8c3a688ed8ada9ca7be8a8f26f1e45cc9ca681ec10423aa32268b86858ed8c32a5aadc6f8076688c3aaec7be8a8eaec9a83436651066e268b867180749a048e834c5e22c2042aaed0f24c3a440c600ea22c8a863245a48c8345d213aadc32e38e6f8b2625a6da948028b2625a6f6948028e8a834c5ecf6caa1d625aa142aa5d2b1aa8c9ca3f2834cf6b1a750caaa8cc else 0xed8f72d72ade626c6c1ee2683f6ba200865884aabc055068ce410f502ef72676ad2166a162685c4b06c6669e7aa8970f6d5e3928345d25187dafe666461010484c8c202a4a90f4f98c14e32494b3cad21663f6a1630a5c4c4af98ade30c5e67aa89686301eeade19cd70626c6c25226a3f65e61ce19e84c71c8c202aad23087aa89669ebc045e6745166a89a2c14cda16661084c8c202a2d6c660d67aa89669e6105b60d489602a66417826a61084c8b002aac6c6ca5aa16ad20b8688ade3ae7be910c6cade15e7da90e688ac4208ad235a7be68cd5ead215e7dac14cf6b769226b6008cf6b766b6922008caa366620b000fa90c0785370426464f497204600841a821a7e56f0930bc536580f9ec14cf686c23ca403321bef3ed6ecf63c6caac720fa23ca1426a834008200801a7c846b0bc536570cf6af274886a2f6c14a56b766b6938008cf83d06b6938008d4e29a6b6938008695086f12592ebac14ffceeacf8b3aba4caa0faa78a14007e007c007a536d0e6469720465926881bef32d5ccf8b0873acaa0fa22ea1426a2b036ce12e00ceea02f4f078bfa1780faa1426a9d28b0492394cf692201ec54cf626a71a92201e826acf6d4eaf2748f46caa490cf62068343664f4b2a3f62fa394a4aa16ad22b215c9cc274b666e4fdcb2aad277215c41ea162742b25c49cc6e4aee15ec9e3927d88c0ccaa98af0c7e19a104662)) else (if j<30 then 0x83278a8825fa3604c87c08e2e0ae1ece2df09ff04cfc8f0a29cb70acc5ae4c88b27c0ce2fc8ed4f0aad478a8824b078a882d823d479e88a006ac2461c5d879e88a006d805b237679e88a006aa240f05d879e88a006ea3028cacd82a4a872388a882a642a47f056e87088f8acacd8267acacd8064e8701e83967765b2a242a07c9e7ce0ae2ae04ce2df0dea9ff04ef54fc8c18f0a9c3ac26e42cb4d80d10b502b05b29a7e987c967e947c008cdf0db2732a56336acc3586aead634e6bc78c87a923adfece6e785b69c478c87a008ad9ed20b30ad473a834a4c21236ccf6b1a13a2aa1d625aa143f29ca71eb1a13a3666b092c028834c5ecf6b1a13acaaa8c2aa1ea25aa143f23d2e00570e8013a7482f6822912e32a5e25e4ba6b092c00cb1a25e0ac6b000a924c144c66b001292cfeac14b38d4e9246f400ab1a25e0ac6b000c924c30c14b1a6b092c00c774ca20ac924e12e28e00ce6df6a02e71068c30e801ea25ea1440c2d90bae32c1458b03c43013a934012906e00890ab0bafab0fac1413a86e638ca0334bc8ebd0f6f72d74a5ea4226a834b805d251afe6556f26a7a8442e26da8e76c14e3217a4309340128c26f48c30fa0f88460a5e26a20ab80974f26646ba68442e26dac305926890f8fb2e9ebb8678d5cb0a76ca4c26ab68f26c6a0a67f28b10ba43013a934012ade30c3aec661a09ca7aa8968a228830be8c4a else (if j<31 then 0xeb669224e879e00034613e6b679092200087ccf63466b69220003888bc6b693800903ad023d66b6938008cf837ab766b6938008e08e1ee00df0de0dd6e68c1105ebf41d01a20deb76008396d80cf8caa0e229091897807acac63aba8a7c5c80a84b40040092eee552e76fad03ac19000e36f32f70d82d00778cacca422ef70d80cf873acaaaac0e222eb7a978c10e7703af32d765c82e44b4e08ce29fd06c1546000e28389d05b2916cf63746fa922000e2ec36cf66c0922000fc2d4a876790000d0041a3606fa048e2ec3ccf81de6c0976df026cb707446d696ee2ecf86c0976048e2e0de4b508ee37082ed4f0acaad80cf8496e368744b4be90bc9109e58cf0ecc8c800de21428e3ea20cb662da5d0ba2c590ea2c19028e2effeeecf0adb4a4a3eab8900090b62d09efb6fed028e2f08af2ef70c800dea283ea008eb482b282b082ae82f0ad9cd003584c49286ae79e87cd12b18ad6a48a1a3e63725ca6bc6083a051e78c87adfe0f05d879e88a006a4aacc2faa1a3e63585ae6ae2e434e5fe10c5b64c878c87a5fe34e4c878c87a3968329c05b26bc4b078a882e0ae26ce2df09ff04ee6d06d01efdcc18ad610c5fea1a9c03e6b9c5ca6089c05b208c4b078a87a2e45b651c78c87ace2fcead48329c05b278a882c32a48d12b18acc5ae6ae5fe3c04c8794884ce2fc2f0a8405ca7ce914dfefc2f24732794884ce2fc2f20 else 0xabeabde572f70bba1742661d6b62df89fc1a49d01d626eb7a8386beb2625ab6235a6ca94800ce76c38caaa8c834c5ecf625ab1ab622aa9bae08e1cce6dee9fd0480ea25ab628505ba9ba266b623526ca4ba00cc16e3c6b092c4c6fe4b2e72e6c293e688e76fb6fe7090556ff4ed867ed78ada9ba8e74d8aadc72e17a3467426ae87a78c92234673213e6b678c87a9223464e087a6b678c9228323465fa0de5ae4b078a87c00084034613e5ae6b679087c000cf6346268b18acca48a2a3e6b665ae6b600034e6ae4bc78c87a928358d4a26cb704bc6ae008928358a4ab760089284bc6ae2e43865fa0de5ae4b478c87a3865fa0de5ae0084e078c87a83237a5fa0de5ae0084b078a88267cd4aa4eacc15aa2a27e3e6b765ae6b600834e2e47326bc78c87a93234e9c06bc9324c878c87a6000e25b208c4b078a87ae762e46089c05b64b478c87a8329c05b27224b078a88235a4bc6ae87c7949228403740de5ae4b479000087c3745fa0de5ae0004e079487c3d88325fa0de5ae4b078a87c000c568405ae6d679087c0003602e47327c06ae8b29283609c86ae9284bc7c08e226cb7009c4b06ae032928d4a26cb704bc6ae0329285fa0de5ae08c4b078a8822e45fa0de5ae4b48248b28325fa0de5ae07c4b078a8822e44b06f278a88295e2e44b47207c08b295e6000e25bc08c4b078a882b52346b6600079e6b6922aac3460d)))) else (if j<37 then (if j<34 then (if j<33 then 0x91a2ec344a4a2142741e0b669c85209a66dca4c602c740fea102142741e0b8c9ba0b44cc00a45a0f72bb0a8840877c13aa52ca60fea102142741e0b8c688e76498ada73c13aa1021428e9ba8bef962e813a79089492aea2c19028e2ea4a3ea72e162a109c86dcf703f4642c740fea104ccfc0f0a2e87a689492a13c2e87a689492a1542e87a689492b044eb6a6672e13a6dc63c73c13a0da4c234472e78c6ae87a9223482f225a4ba6bc87a9323484ba78c6bc87a932ad413a5b60966be78c87a46e426350c6013a0ea97a78c87adb6ada60269c03678c87a34413a00c7946ae88492235a25a8844ba6c200c93e35aace13a6ca00c794884ad49ba5ba0966be79488509c46e426840c609ba2dc0ea5ba794884266b620944ba6ae00c928352a54266b624ba6ae92800c00a24ea000a03c9e009e08e4bc6ae928009c009ac0981a98c16d442f24bc6ae928266b620d84ba6c200c93e4e9800980096009408e4c66b092cad49da5f00966be7d490034825a4ba00c6ca88094843e73a212350c5ecf6caa13225a9ba88097477a426212350c60cf613acb20ea25a88097aebe688602cf6b26cb2aa83f221225a1d6b62350a56b7626e6b6938008b543dc266b626ca9a400cb1a26eb7a36a6b092c07ed0eb7e74426e2f26c293e83a73acf8b1a3dacaaa8c2b01d6a1426640cb62e08e1cdfcce6df6de09fcdd8f56e68c0906905ebf else 0xe8463445fc0dec5a2a64b67f4890a4a5fc0dec5aa1025c210b681d22a60984b62e21386b4796886924e2e8469bea4aa1029e2225b01d22a66dc4b62e21386b4796886924642a945b09be3f4a4c5fc0fec5aa1025c210b681d82b44cc2e213c6b479287e92a2e213c6b479688692a2e21546b479287e92a3445fc0dec5a2a64b67f4890a805fc0dec5aa2225c210b681d22a60984b613826c0b60126d68d092464225c13803072489892413c0a46be9a879287eace34413a5b20006b079e87c3442e813a72e6b679087c922ace34413a0006b679e87c34825a4ba0066b088092c34825a6b092c4c68800063482e813a7446c279088092a34825a4f28806f693c006350d80cf613acaa0e225a93c88000613a0e20b279000688092a376d80cf6caa0e225a93c8800064620f013a00679088092a34425a4ba00087c6ca92234413a6b09227ce87c00034413a79087c6c2000922cac3440de25a4ce87c922000a7e35a25ab624ba6b092c00c35a2e413a7326c27908ac93e35ab624ba7ce6ca94800c36625a4c68e46b092c02813a7908ac6c201a93e834c5e214d80cf673c13acaa2aa0e2a1425a9ba8e40ea5ba0a04b40047908acc588345bc6be7908ac01ad3e352266b624ba6b092c00cd522543521de290b8e4c66b092cd4426cb704ee6c203293e642266b624ba6b092c00cb8e08e4c66b003292c73213c6000e25bc08c826) else (if j<35 then 0xc4b80103644b8010cbca8a5be37c4b801012abaa5be9be4b9083706170416c28e4508cedaf22cbca8ad08b3eeda4687cc8d8524ed2ec4c3ccbca8a00b8e14e1ee04cf2ec4cbca8a46649a79287e0a4dc5102710070fe78fc78f4d0fcbfd0a2bbc78c87afab6f8b6ecb6f6b2ecb2f4b0f2b062b6f0b4eeb462b4ecb002b6eab4e8b402b400b6e6b404b400b44eb200b2e4b03cb000b0deeddca010f0dcd04b0ecf4d0fce6ac0b06b0b305d01b0acbfd0a2fdf0febe107d00f0e6e66bd4f6eb5ce5ef690e2bd3102f60dcabcf0df09b0d8f5d0370d30cf0c90c4e270e070de70dc8e00aeda8cd88c1aacd67ad47ad27adeeddca010f0dcd04b0ecf4d0fce6ac0b06b0b305d01b0acbfd0a2fdf0febe107d00f0e65fe338ad636478e884f3046e794884d078ce78cc78ca8cc88cc68adeeddca010f0dcd04b0ecf4d0fc4eac00acccca845fa464c47ac27ae1ae2263e3444b66b079e87c9220003444b66b07ac87c9220003444b46c279087c9220003440de4b60009227ce87c13808c6b079287e9240043521386b000c7ac8a292c2f213872e6b079287e9243526b04b68108f892cd442f221a26cb704b66c292400aac14e2ed7ecfcb1cace72e138cacac85fcc620dea1e2224201d22a65b09be2e41387326b079287e9241386b000c7ac8a292c73213c5bc08c6be79287e00a8ed4f705226ee7ac8a200a6b0c4728386be79287 else (if j<36 then 0x2c88ce08e1cce4dee9fd048fc4c1ee468385c09d600bf26acaae9ae0806a23ebc00bcdeca0eddb05adc3006a822c214c3464e487a6b278c92e49c42434615a88892e7f6016cb0b40acca845faa4ea123463e2b6c5c6016ad03826b278c87ae08e20ce4dee9fd04ae6906b018bfafd8ad01ac0f29d4a123f0b6c5c6a845fa3984bc78ec46acc6c4794884e08e1ece4dee9fd04afe4134bacacc9bcc3ead06d078e88452a78e97cdcce305c632471279504ae388385c69d46e67bac447a88a46c47f06c46e67547a86d05a6cb0d2634692e0172428a9064ab6c92e01658ecaed84b6c3a692e017222920b8e08dee0f2b6c92e01634a5b44c403a6b878e888a88ad073e5fec761f038078ee0ce20deee6cc0f064beeefc538e38ad01aa760c7623e1f05b4c32a845fac5cacc73078ee20e04dccf28c920fcb7273e78eef05287ba91cc5c4247ee6ac77e6aca905fe33aad039a78ead09dc6b278c87ac6411e811c7ae0ce20deea0104ac1ae38ad106f0b8fe1100be3080d2475e1a8a9460e3ea9bc13e32c7269069ad030e3aa4442252709cb5675e152828d6c42c1a6ecac5260079287e60079287e0a435c74a5be6b87ca8a6cdca883804b89aa0111a191889168714371216edaf7cd22b3ecbca8a680d7b10870e8600bb0c170a161ab8e14e2cdeeddca0cdcd058e6ac0b06d05d026beefe2be3016fee55cf06544edaf7c5be35 else 0xb6435c4e2960038cae39c4ca960038e08e1edeefc4272b88960038cae38a4ca97efc4b2c7547b297d32becdeab09b204a6ab3872d0aae47621b034a5b44b80106b878e88834a5b44b80106b878e8883e2b1eacc5fa0fcb725b40ba01078e3e235c5faa845b44b801078e3f0b2c15cad05fe0fcb725b40ba01078e84e9be5be4f86ac79287ec48ffa424d042829beccc10eacc7305fac5ca1a2565be89c2ee5be4c86ac79287e84e9be5be4f86ac79287e2ee5e852e6ac79287e34a4c494c6b878e888a905fe3f039a5da4f678ead09dc6b278c87a4ec200c2f78fa2bbe43284e52c7ba8c4dc9200c0e0ca0106aff0560efc538ffaee4f78d3cf40ad0d46a123f0b40acca845fa3fc38c5cc0827c2ad63ac6b278c87ae20ced05101a1ae0f69deb927c29b02ee5f66b278c87a8eb4b1043284e7f88c4a845fa5cc35c4f678ead03646d078e884e20ced04a55e0fcad05da9de78ead046e2ee794884f78432ad07ba8c53628eb3032ef4f8ca90b0e7800f664aa462302bd34131885168532bd3040dc5009046fbec1ceb3094e49084ef32e850e852caf2a812881084d2ab2cd2834826092e6e0880002cae3502608804da92e002d8435414c00288092e7b6d84cae35426088092e002e08e1cdfcdeeddcdcce68c0905ebed07a14c0f2b6c002582d7e34494a020caed7e64a38a94a020e1cfc4b9073682a94ac38d842aa5c09ba8))) else (if j<40 then (if j<38 then 0x3c48e0ce1ecf4dfb04ce7a562262acc9e4ad634e6b278c87a92465b69c46b278c87a8eb0d86d0cb30ad4cfc34813826092e6d4880002cae3502608804ca92e0021445b80a66b400279c880354cae0e62608804ca92e0028441446b479c880002a8ecaeb640e62769340ae4be012f923442ea4be7b289e93464aaca344a50276b884be934012caeab20e6276b640dc4be94a020d4610ab904be0207b294a0e6cae26488c4ca97e086d468386000e63e4b645b84ca816084cfc352d7e138cae26488c934012a86138736c70b6408e79894eca80e6d7e736ace13860a9c22a85b87a488cab2138b6408e7b204094ec30d84d7c838a860e63e4600b645b800e798684a964be6a2934012c0d0670b0bf8fe1100d0aae4762138aae2e09c25d41442e26b479c8873ab6ce0138ab03529340121382e26b479c886c30ed62e26b479c88700ad0aadc72e138346ae40166b87b08a6b32346b6492e6fc82e016682d46346cb0272b6c4e292e016cb0b6c3464e292e016c2aa90cfcb6ccce0f692e016cae3a6b644ca92e016e08ff2b2c0f2d4692e016cfcaf4ccec6e6122bc38c8d6d84878784caec6e61222437a8b4e08e1ee02df2ddedcee68c0b05cbf6ef81b25dcb8804ad84cfcaf4caec6e6122bc3de8b4daeb927540f633c7b29b4f70ed6d840e67822dec6e6127a48b4e08e24ce4df29fd050e6906f018fd8f08f8ed36188600838 else (if j<39 then 0xa6d078e88446e340ad09ba5ba6fe7948848329d65c04d86cc7ba8923689f04d49286ae7a88a42ea2a04fa6c48a495200dc09a4d86cc8929521adacb02608ae962002d8c2603548ae96200200da1002608ae9620034448e94e4aef6a8ed8cb58b1422427142b2db8b2eb1274c3464b06ac78a87c922000424b60346b18acc73013ea845fac5c0e43e22ae1d45ae7c4d90d06a48a12346cb0b18150acc730a840f45fac5c3e2b602ae2201d45ae39e6ac4b078a87c922c34424b609bcb18acc730a845fac5c0e43e22ae1d45ae7c438d800d800d6c34e7ac1ab18acc730a845fac5ca48a122203e21d4b602ae5ae9bc2e44b078a6ac89c9589e04b078a6ac89c95800d447042489c95804c00d340d13ed004d000d008c4b06ac78a4ace3ece00ce00cc08c4b06ac78a00cad568324b06ac78a34a5ae4c40006ae78e87c424b6034ab18acca845fa0e43e25ae0007c4d90d06a48a1234acb0b18150acca841365fa3e2b605ae000b1e3e6358accb605ae03a6ae7c2470424150acc5fa5ae88803a7fc46c1582e673eb7c6bc7a29328329f65b24b06ac78a8c6c32b183e2accb605ae0006ae78e424470b60b18acca845fa0e43e25ae0007c4b1e46c8362e6acc73020eb605ae6ae7a28329e05ae78a4b06ac89c4ec800c820c61ac60bc4b06ac78a4ac63ec600c600c408c4b06ac78acb0a845fa33eb18acc34aacc3626b278c87b else 0x782580e025e4fc9209b800eee746444c000a89e96c00ecb5ab167861b63444b26ae78e87c9260003445ae4b20006ae78e87c3484b06ac78a88a926002d482e673e146b726bc78e926b183e6348ad0b825b40026bc78e5b208c4b06ac78a87a0028323545b24b06ac78a88a46ad48608b18ad01463e60f0b825b40027c400eac40e96ad06085b483088a002c322e67306ae78e87c926b183e2344150accb605ae6ae00078e2ea6ac4b087c78a92664c2eac5c0e427a4b287c92600e8e7ac1aa845faa48a123e2b605ae4b20002e66ac4b078a892926c40b182e673eb726ce78e92600e6c40d82b18ad05fe10e3f0b825b478e0202e45b44b06ac78a8848329d65b46ac4b078a89200e449e64c91e9260882e64b078a6ac8929282e64d47a26ae89c92800e2d04b1eacc150a1a2823fcb605ae6ae04e2e6b744b06ac78a98000e046c2e66ce7a29802e45e04b06ac78a88c00de8324b06ac78a89234a4b287a6b278c94034a64c0e42604b288800292634acb02600028889404b234853278c6b287a932304350ad01465b66b278c87a350ad05f80026b278c87a832354ad01465c00026cc7ba892cc41461002600be8ae9260023629c45309b66b278c87ae7afa42eacc42624fa88895234e0229326b278c87a4781b45b66b202278c87a6409e22704d86cc9648923569ba4b294c6c479488464c0e427a4b28c8044926c3e02094)) else (if j<41 then 0x5ae6ae0244b008c6ac78a87e92401c2e6b744b06ac78a924010446c2e66ce7a29242e45c24b06ac78a87e01028324b06ac78a87e3440026ae4b278c87a92834a4b287a6b278c9360e009a4b27ae88892600234a0e47dc4b2888002926cb034aa845fa0eea48a122603e2b825cc4b200234e4d46ae78c87a9283622ea7386b287a78c936362acc14a5cc0226b278c87a0e025e09a4c088800a9360ee7dc4c000a8889360100dba14acc40ee2a28889360502ee34e1646b278c87a92434e0229326b278c87a1565b60966b202278c87a8521645b66b202278c87a00fec2eee46b278c87a0228321566cc7ae89205400fcd5085272a7dc05434414a6ae02078e8849283562ea7386c4884794926356acc14a5cc0526c47948840e025e09a4b289200a9266440e427a4b289e00a92600fa696e74ea4c1a9fa4b28c894c36814a0349286ae7a88a42ea6c44c08987fa95200f8c2ed2cacc2645cc6c48a405225e09a4c089200a94200f64242ea4c089e952c2e2ee9c26d07a889892400f4ec2c2eb36ad61d8b682a85b09c26d07a8ad41565c20966cc7a488c00f24782ee6fe7fa89800f08324d86cc7f8892b1c354b809366fc7ae0026440ee4c000289e936cb02600ee5348ae9360023e00e04fc7ae8cc93605042e2a40ee4c000a89e93684a78836cc82d8c2b09f86140e05c27a488c472c829e2d8c1760e07ae8b694e686c7a3 else (if j<42 then 0x22142683e21d4b602ae5ae9bc08c6ac4b078a8829440043022784b06ac88294401284703026d689c95808c6ac4b078a88295e0042e45bc4b06ac78a88201268324b06ac78a88234a5ae4c40006ae78e87c3582e67306ae7a2888928b1e3e6358acc5ae6ae0147c22e66ac4b078a88293246c1582e673eb7c6bc7a29320124e4cad61b83e65ca6bc7c20262e45b24b06ac78a87a8329c05b24b06ac78a8823f22012201202be5f49c072c7fc8c6c32b183e2b60acc5ae6ae00078e83646c2e67305ae6ae7a289d610ed04b1eacc150a1a2823fcb605ae6ae04e5ca0bc4b06ac78a8835f0c46c8365ca2e67287a2011eed42e44b06ac78a8835d0a8324b06ac78a88234234e9c49326b278c87a011d5b1a011a01195b1601169c45b66b278c87a01144f12011211100111590e3b0f570d550c390f530d510d4f0d4d0d4b0a010f490ce50d470c3d0ce70a4f0c010c050a010a42a640d56832d86d0cb30ad43444b06ac78a87c9240003444b26ae78e87c9240003449284b26ae78e87c0003444b06ac78a87c9240003444b26ae78e87c924000b183e2344accb605ae6ae00078e34c4b06ac78a87c9260004b009a6ac87c78a9260006442eac5c0e427a4b287c9260108e74c1aa845faa48a123e2b605ae4b200034c4b06ac78a87e92400a4b00946ac78a87e92400a1402e67306ae7a289c9240106d04b1cacc140a1a2763fcb6 else 0x8c4b06ac78a87a92200069808c4b06ac78a87c92200069808c4b06ac78a87e9240046984b008c6ac78a87e9240045b808c4b06ac78a87e004013a4f38013801364b06ac78a87e94e08c4b06ac78a87a92600269a3504b06ac78a87a9260024b00a278a6ac88092600213a0be6da7908809260020134c3ae72cf6b18ad0760cc0a92608c76a48a1021225a3e61d6b6c2ae5b49c035a4b06ac78a8829260044b008c6ac78a8829260040e20a24b078a88292601a01324762f47908ac92634c4b06ac78a8829280044b008c6ac78a88292c0045bc08c4b06ac78a88200401308324b06ac78a8823464b06ac78a87c92200013e0aa6b679087c922000cf6a48a12346b18268acc7303e2b602ae2141d45ae6b64b00926ac88278a9300086483027301502626b6888930012ec34c2cb1eacc730a4ea2a23e3e61d4b602c85ae9c06b634e4b06ac78a87a9320044b008c6ac78a87a93a0049c04b06ac88278a93a012c4386488c699208a0926ac4b078a87c922000c342f47306d679087c922012ac34dbccf6b18acc730a845fac5c0dea48a1))))))

def layerP9 : Pages := fun j => (if j<3 then (if j<1 then 0xda14eeb35f8566beb63b26f47eeae81591302a6e63ffc75188d8a2260102a6be3f5ef4f623da9875d62703e23119c6b0d58d674b535d743f941589c10aaa09d54e736a633f5539cf83b6a81462ce58aea53155e0f27df07d48032003d377ce9ac8eb4806d29823fe23087a8a0f01462ca98aae5374fea5e73d07627a589bd544d9eb964996ec9972766edf149bbdda8f70a216e8a5ee08aacb89fbb727a9ef9426e565d9b76aa772d47c2daebe56307be293b6ec99ef780d527aad4657c548a4520ffff44515483ffc756bfb659d31ddb232a4efbb49f5f60f61d4b26baa609392c9ace976fec23b10a7b5bb54f38e97721d3da83bdf6ad70da96f7dabdc369b0a2e84145d042957d851d3b0a61ea14f0b42985805179c0a39d41512702a2585f30bd0a34241512e428b73852e250a2f3a14fc1f2b5cc5c5c08bdeb557474e829713def5a10a5baa14532c293b58541e19361fec6f216654518d9a2bf46960f180000746050708070e0314040508090704070708080c1a050601020a0c04050905030508040a0405030c070a0b030c04250407151003a5850707040404032819060a040507070c88010513050411a5080a07060707071d0c01000003020101010101000101010204050d01002a060a0a0909270a040127030e270709080d0101060100010101030a0905080502010a09272d01020110010e0e2e200201050101 else (if j<2 then 0x935881432cb64d762da5e1ad07c7720fa564d757a96262b5136565898b48c46d83de2107b10a21396c42f9c0a31512311e28ff7c44273883bc5907627ea26cfc1f1dfb95ef972c93f2766f5bc61fb851217852fee8a5f6087dcb89fbd727aa2f8a4f5f284ebdd4c57bb52b2b184deea6cb764f216b58f2b184063fadb764d17bb526cc765598923b624e96622fa5d8dfcaff63ea26a303628ecb0825963d9ea267d19a04ecb0815963beaa745f54e78863a96707612aa9b261da2ca228d74fd7ffa4efd14bcf1e93d5bd5b2c9a4efcf11456e7ed3f5db23c83ffdb084edaad7f1c2058ba4efa81df1d698dede000dfb9cfa167fe4b31bd0c18aa59762cb0629065d880d9897ccb7caf6625f693bf9527ab5ab874d4bc3d2ad827eeaedec0695d56cb4a93bf3553ca9b13833542d0235b67f07608b0ea011188f6a9ce1c467dcc0291f48f33a98df28762b7a4f59349eb4f71c5f4fd8b0ab65b749dfe6979d40542ef0a31634c06ae6b10cd3eb28a62ab74bc3602a179569c999627054bc3665898a5301cda89b294fac7633ae1c1ec58964db14bce769894652f0cd88540f10a82028aecc1db68bb26b61e4d46217d3cd6488962be3076d760edaf0518a9a8a0bd10a7fa0f8fb4b1322a8a0f37f87c621666c42f9d9f663d10b342d80ed65be4d81a2d36c060281d44c0d10fa09bc14137368635f503a30b5d5616670d281d0e else 0x6052ee4bde5b97bcba2dcf7f4929a4a4c85d1231c6a9e58f07611b0ef2325a0ca4d35ed2f3a70a8b7e15170a97f6dcfb0afa5fdb54c123e7e22e52ee099ac41f4bc35f21e005ac3bdb58c3f8f217ed61b150293eb2efcb67ac8ed8d4063d66da4d00f67aafe7a71ed9c432bdf6c1269962cce19d1616db2ef0349a01a4d32c88dec28c871b5e2d72ae245d72945c564038ac99638172f510e3b2eb0fd5046ecb1d8d18933a317635ebfd2a9e6cd74d93ae4dcfcbc9ee83a96d9fe78a0ea716804fa8f00059d71ab2c1f1675c3ebce6d854e2eaf60655c9822c12fcd788d3af16916ed4fee5a8e5bb535c9df5b7c5daee15ac5ca16db8569d95aeb2e2956df2b1dcacbaf7bc06030d925ef00abde02f7285aee15ab5f176db76a6f729102e50bb5bc350b8730d70e5c6e12e15e12a2cac0f9726f62e12e0dc25c3cb0f696f0d6af755e64e1a1a03c038a4c06dd0bfc92c898dbbd3199efe333e485892daf398f36c1ba11518d78863af39a35c493abcf7757b29ee5893d5e21b6c12f857151eae4bfb5e21bef76a95bafa9b95efb72bdfede1a7dc2891bdd4db7847bef0ab95bfe4dc10fbb961ecef7531dc9bcfb95f017baaeef75378545bea4fb0f4bb822ad966529c6a9f88bf4a7cee97703db9bdf924dbf54f396212345efb6a8848bb7f4f76ce219d0c449a09c6765d62281371d03a94a07acb4bce982a2e4cd61fc0a8b9)) else (if j<5 then (if j<4 then 0xa6a99a6469260979986819c96a58929a82aa328a1f8689967c1ec7a9e6769d2518c85c138721b0699a26799a651865e8c65b9605193647910201fc7c1e8751c8701b86d1a86918854130390004c1684c118400f03802008022ffd00000328000c8000058000146272d189c000002d00000200168375f00000005101cea1fdfd1226a2aa142d0fefd89134f54fed6244d3423b0784760d54f39283a91a2394c8745f744e86689d08247497ea49273e7dba27fdec664ef8bd7ff17b02abc5bcd03a3aa160a76e70b68e38047d88097febb4099fa8e62850267fa1391f913ec2cb1ec527abfa5119e8c55869771255b2d1a4efdf56c1667ce765261ac80db8b3e80732d54ed03aed816f9340b0b2814a98545c7a4fb21484d183b31dd21359a5dc33484d3e11d80d2615d924dc31c018f2df21e5aa938ec41f3d3a364abd4c956f5810e53422376947ac553fb4a51d49021c7e0438ac70059b90ddb1d9ede03f60c767b88675e701e45ead966c0ef2380f21a151722979dd4fc4c3a5e1d3484bd67e22ad2ee06b76009784a8ef7569d9d7730a9c6f5e2d443be6341ef0c8410b907bc7e7e2084b26bbdd35f907b0ec2a2d4def887bdf0f996aa46fb7505b60d3889d27ba986ebc5a9579cda0a9c715e70ceb9309553d15bde5e1732ebee2ac3861462cb7c9996f92ef96f685454fb96fd995ae66f796d5d1d3b0c342b6ee0402cec else 0x750f906044f98b4be13c8789a050a4a112111490a470df647dd9049a0104703be602baebaa8323c7e2e3d4a93aebaa82e948f1fb6cc90b8a93aebaa82db324738b8ebaf2a0c8e738b8ebaf2a0ba523c7e2e3aebaa82e948f1f8b8ebaeaa0ba523c7e2e3aebaa82eac8c408fd22b4678b60dc47cca1e8970d722383218e30fc1907b365d95d1b0631384e504852047a7840c143f0e413e8f152f246d1ac691738e8eb8c2f8bf19ab2ea2df19352fb98a75894890fb1837c7109317c5b13248161b902948e189e4389088c480688d963b0796f154175780dcfc6598f041780dcfc88c796f1963b05d561780dd0588c796f1963b05d551780dcfc886201a21e351f2005425a62188068878d47c80150969028d10f1a8f9002a12d30ec390dc330bc2d0a900f1ad2728606a002f1010743bd57785800f50470c990202184c6f8460e82e05194ba4993b0bcdb70c06dd400c600eeeaf900b7500318ae80eeeaf87bbfcfa8a04990c033b87f3ea28126433e2033b87f3def4b1ca9ba2753d02b9508b13c8e3c0e93a4589886d22aa32d6b3b9ee79e4d7b2e7939ce6b4cd0b80de8e6d438a8d34ed3342d00d8e037acfb34d7b767716a6aa56d2b5edbb6ad116a6aa62da364d7b449596a98b5cd6b4ad0b4036356cbb508d34ed2b42d00d8cfb342b1120266193634085e8395b802b42ccb22c6b0ab8ab1722f1b217206a293a53a749b) else (if j<6 then 0x2ca6c9a4352c4312bcacd98481103e0e95f1c184701ac0195f1c184700072ab32702fe1e202ce9c0fa4089ca46e114488104ed004b6c6e609be6ab888d94488104bc816b62f41d014a23acbd86a7d01c591bd15bf6908028629aba01ebb86c7dae6c30880c92eed00485a991d9be8c91cbf83080ae4ef82e80286649c6252242d91a4b30a1e02cc20828482af3af6219f407200a5bccf6322adabe5589c2d12a8b918ec80270a7e4281a1d9feb54089ca46e114488104ed004b695c641c29f3f45322642828212e28990a0646e609be6bb888d94488104bc816b62f41d014a25a8c07597b0d4fa178fa50ddf8a9207e5d94294a5aa541ec789223a304df0ae2981139095237089828849440512088f304df0ae044e42548dc2260a21211013c8223c02440820141f4e972381cf8800eb2ec1ac35da0d063e2003acbb06b12c7ede2a4eb2ec1ac4b1fb782ebacbb06aeb2fc1a80033b061abacad2ec1abacbb06aeb02d381ddbf18155778383f56574d6194db16e5951da4890652945f084a106718d554bf180c738609299c28c628821495c202852229424f691280c85922cdd93a4d74c6658a4c92e4a2d9ee57809760383f5487ba0d4f409778383f6497fdeb641d03a0bc49dca2957d76194aa4502a497fdd03a0bc2957d762242d84042147608ae8e4c63882c3522781d3c09df6724992a84d1608a25013795810fd07049 else 0xc5924eb000ba86a7d04420493acba86a7d2a2eb2ea1a9f4001681d9fea82d50181acf3faa98680608e87a9ec5924eb000ba86a7d1826f856953984d14425a202890448834c52304200659c78609be15c089c84afe246e113091144242202790447804c480a8729ceb2fc1aa04001c66b95a42036c408cb5b5819ac02990848b0e22a1a15134258a64212201aec1aa04eb0a448106edaee1b1f63092041bb6bb86c7d9ac309cc48106bb86c7db58291064801ebb86c7db54ff3dac5c590528094b96563b601cc12fcbd2ecb92dcb5)))

def layerP10 : Pages := fun _ => 0x8e9d01b02cde2036059bc57fef7cef8f0d4223c6404cf0c2c35088f190119fb76a88f190119fb70e88f190115410b0e22a467cd3b80fc4426a8cf9a770603f7cf4435467cd3b09d397041bb60e98e8368c98b05e9415cb56294884e1800b962a50992223c70d182c5090c142020000060000017000005800000c000002c0000010000f7800000035bcb9f013d20e722a4e4d1e2c1997eda7171519a0505e0c4806d088fcfc11859ec230a4604d1cf839a39721050ba8e30c53ec60740d88e265b16d82b62e1ab04d20d4d9a39ef149b55ea04c8304098ff28131ffb185a0a630a49cc5c35d934e429f3477b8e68ef70ccccb85351a4df348df5a72d9154d1db039a3b60b3331e9e68eb92cd1d7339a3ae4f3330f266908954d1d3479a3a6ab3474d26665ff5cd1cc0980308870060f5630856f416217d82c791f005954e00b272c48299d88e9a5d11cb8fa0b0ecfc52183e0ef9cb714553ce2b342f45722008ac9a9b14553fa26fb4ec4df2bf9a41a984f29cb268e7bbcccbfecc34000706c6860808000186090b2b050028000032

def layout : Nat → Layout
  | 1 => ⟨0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 2, layerP1⟩
  | 2 => ⟨0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 4, layerP2⟩
  | 3 => ⟨0, 1, 1, 2, 5, 1, 0, 3, 0, 0, 0, 0, 3, 3, 3, 18, layerP3⟩
  | 4 => ⟨0, 1, 3, 4, 7, 1, 0, 4, 0, 0, 0, 0, 8, 8, 8, 99, layerP4⟩
  | 5 => ⟨0, 1, 5, 6, 10, 1, 0, 5, 3, 0, 0, 0, 64, 64, 64, 464, layerP5⟩
  | 6 => ⟨0, 1, 8, 8, 13, 1, 0, 6, 5, 6, 11, 0, 319, 353, 353, 2550, layerP6⟩
  | 7 => ⟨0, 1, 11, 10, 16, 1, 0, 7, 6, 11, 16, 0, 1768, 2011, 2011, 15963, layerP7⟩
  | 8 => ⟨2178, 12, 8, 8, 19, 1, 6, 6, 0, 0, 17, 0, 14088, 15346, 58906, 62269, layerP8⟩
  | 9 => ⟨609, 10, 5, 4, 22, 1, 5, 3, 0, 0, 14, 0, 1264, 1404, 15411, 15675, layerP9⟩
  | 10 => ⟨72, 7, 3, 3, 26, 1, 5, 3, 0, 0, 10, 0, 144, 164, 2108, 2316, layerP10⟩
  | _ => ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,fun _ => 0⟩

end Astra1182.Packed11

/- Packed copies and relabellings for the minimum-degree classification. -/

namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d1 : slice (dictTest 11 shapes layout 1) 0 0=true := by
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r1 : slice (rowTest 11 shapes layout 1 (by decide)) 0 1=true := by
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d2 : slice (dictTest 11 shapes layout 2) 0 0=true := by
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r2 : slice (rowTest 11 shapes layout 2 (by decide)) 0 1=true := by
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d3 : slice (dictTest 11 shapes layout 3) 0 0=true := by
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r3 : slice (rowTest 11 shapes layout 3 (by decide)) 0 1=true := by
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d4 : slice (dictTest 11 shapes layout 4) 0 0=true := by
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r4 : slice (rowTest 11 shapes layout 4 (by decide)) 0 2=true := by
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d5 : slice (dictTest 11 shapes layout 5) 0 0=true := by
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r5 : slice (rowTest 11 shapes layout 5 (by decide)) 0 8=true := by
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d6 : slice (dictTest 11 shapes layout 6) 0 0=true := by
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r6 : slice (rowTest 11 shapes layout 6 (by decide)) 0 29=true := by
  iterate 1 (all_goals apply slice_split)
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d7 : slice (dictTest 11 shapes layout 7) 0 0=true := by
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r7 : slice (rowTest 11 shapes layout 7 (by decide)) 0 136=true := by
  iterate 4 (all_goals apply slice_split)
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d8 : slice (dictTest 11 shapes layout 8) 0 2178=true := by
  iterate 8 (all_goals apply slice_split)
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r8 : slice (rowTest 11 shapes layout 8 (by decide)) 0 1174=true := by
  iterate 7 (all_goals apply slice_split)
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d9 : slice (dictTest 11 shapes layout 9) 0 609=true := by
  iterate 6 (all_goals apply slice_split)
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r9 : slice (rowTest 11 shapes layout 9 (by decide)) 0 158=true := by
  iterate 4 (all_goals apply slice_split)
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem d10 : slice (dictTest 11 shapes layout 10) 0 72=true := by
  iterate 3 (all_goals apply slice_split)
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem r10 : slice (rowTest 11 shapes layout 10 (by decide)) 0 18=true := by
  iterate 1 (all_goals apply slice_split)
  all_goals decide +kernel
end Astra1182.Packed11
namespace Astra1182.Packed11
open Astra1182.Large Astra1182.Large.Board
theorem dictionaries : DictRows 11 shapes layout := by
  intro k pos
  fin_cases k
  · exact (Nat.lt_irrefl _ pos).elim
  · intro i hi
    exact slice_at d1 (Nat.zero_le _) hi
  · intro i hi
    exact slice_at d2 (Nat.zero_le _) hi
  · intro i hi
    exact slice_at d3 (Nat.zero_le _) hi
  · intro i hi
    exact slice_at d4 (Nat.zero_le _) hi
  · intro i hi
    exact slice_at d5 (Nat.zero_le _) hi
  · intro i hi
    exact slice_at d6 (Nat.zero_le _) hi
  · intro i hi
    exact slice_at d7 (Nat.zero_le _) hi
  · intro i hi
    exact slice_at d8 (Nat.zero_le _) hi
  · intro i hi
    exact slice_at d9 (Nat.zero_le _) hi
  · intro i hi
    exact slice_at d10 (Nat.zero_le _) hi
theorem rows : ShapeRows 11 shapes layout := by
  intro k pos
  fin_cases k
  · exact (Nat.lt_irrefl _ pos).elim
  · intro _ i hi
    exact slice_at r1 (Nat.zero_le _) hi
  · intro _ i hi
    exact slice_at r2 (Nat.zero_le _) hi
  · intro _ i hi
    exact slice_at r3 (Nat.zero_le _) hi
  · intro _ i hi
    exact slice_at r4 (Nat.zero_le _) hi
  · intro _ i hi
    exact slice_at r5 (Nat.zero_le _) hi
  · intro _ i hi
    exact slice_at r6 (Nat.zero_le _) hi
  · intro _ i hi
    exact slice_at r7 (Nat.zero_le _) hi
  · intro _ i hi
    exact slice_at r8 (Nat.zero_le _) hi
  · intro _ i hi
    exact slice_at r9 (Nat.zero_le _) hi
  · intro _ i hi
    exact slice_at r10 (Nat.zero_le _) hi
def cert : Certificate 11 := certificate11 shapes layout (by decide +kernel) dictionaries rows (by decide +kernel)
end Astra1182.Packed11

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H1_R1.H2 :=
  Astra1182.Large.complete Astra1182.Packed11.cert
