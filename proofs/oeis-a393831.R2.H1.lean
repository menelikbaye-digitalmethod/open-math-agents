import OMAReductions.R_oeis_a393831_R2
import Mathlib

/-!
The oriented-run factorial moment bound below is from `oeis-a393831.R1.H1`.
-/

namespace OMA.R_oeis_a393831_R2.H1Proof

open Filter Finset OMA.S_oeis_a393831
open scoped Topology

namespace SeatingEdgeEvents

def next {n : ℕ} [NeZero n] (x : Fin n) : Fin n :=
  ⟨(x.val+1)%n, Nat.mod_lt _ (NeZero.pos n)⟩

private lemma adjacent_symm {n : ℕ} {x y : Fin n} (h : Adjacent x y) : Adjacent y x :=
  ⟨h.1.symm,h.2.symm⟩

/-- Each original undirected edge is inspected in the positive circular direction. -/
noncomputable def bad {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) : ℕ := by
  classical exact (univ.filter fun x => Adjacent (p x) (p (next x))).card

end SeatingEdgeEvents

namespace SeatingFixedMoments
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem fixed_on (t : Finset α) :
    (univ.filter (fun p : Equiv.Perm α => ∀ x∈t, p x=x)).card =
      (Fintype.card α-t.card).factorial := by
  classical
  have eq : univ.filter (fun p : Equiv.Perm α => ∀ x∈t, p x=x) = permsOfFinset tᶜ := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_perms_of_finset_iff,mem_compl]
    constructor
    · intro h x moves inside
      exact moves (h x inside)
    · intro h x inside
      exact by_contra fun moves => h moves inside
  rw [eq,card_perms_of_finset,Finset.card_compl]

end SeatingFixedMoments

namespace SeatingObservationFibers
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A prescribed restriction on a set of vertices has exactly a factorial number of extensions. -/
theorem agreement (V : Finset α) (q : Equiv.Perm α) :
    (univ.filter fun p : Equiv.Perm α => ∀ x∈V, p x=q x).card =
      (Fintype.card α-V.card).factorial := by
  classical
  rw [←SeatingFixedMoments.fixed_on V]
  let e := Equiv.mulLeft q
  have eq : univ.filter (fun p : Equiv.Perm α => ∀ x∈V,p x=q x) =
       (univ.filter (fun p : Equiv.Perm α => ∀ x∈V,p x=x)).map e.toEmbedding := by
    ext p
    rw [Finset.mem_map,mem_filter]
    simp only [mem_univ,true_and,mem_filter,Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨q⁻¹*p,fun x hx => ?_,?_⟩
      · simp [Equiv.Perm.mul_apply,h x hx]
      · change q*(q⁻¹*p)=p
        simp
    · rintro ⟨r,hr,rfl⟩ x hx
      change q (r x)=q x
      rw [hr x hx]
  rw [eq,card_map]

/-- Bounding the number of recorded observations bounds the number of full permutations. -/
theorem bounded_by_record {β : Type*} [Fintype β] (V : Finset α) (A : Finset (Equiv.Perm α))
    (obs : Equiv.Perm α → β)
    (identifies : ∀ p∈A,∀ q∈A,obs p=obs q → ∀ x∈V,p x=q x) :
    A.card ≤ Fintype.card β * (Fintype.card α-V.card).factorial := by
  classical
  rw [card_eq_sum_card_fiberwise (t:=univ) (f:=obs) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _ : β, (Fintype.card α-V.card).factorial := by
      refine sum_le_sum fun y _ => ?_
      let G := A.filter fun p => obs p=y
      change G.card ≤ _
      rcases G.eq_empty_or_nonempty with empty | ⟨q,hq⟩
      · simp [empty]
      · rw [←agreement V q]
        apply card_le_card
        intro p hp
        obtain ⟨pin,ey⟩ := mem_filter.mp hp
        obtain ⟨qin,eqy⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_univ _,identifies p pin q qin (ey.trans eqy.symm)⟩
    _ = _ := by simp

/-- A forest is reconstructed from its root labels and one of two successor choices per edge. -/
theorem forest_bound {R E : Type*} [Fintype R] [Fintype E]
    (V : Finset α) (A : Finset (Equiv.Perm α)) (root : R → α) (source target : E → α)
    (step : Bool → α → α)
    (propagate : ∀ P : α → Prop, (∀ r, P (root r)) →
      (∀ e, P (source e) → P (target e)) → ∀ x∈V, P x)
    (obeys : ∀ p∈A,∀ e, p (target e)=step false (p (source e)) ∨
      p (target e)=step true (p (source e))) :
    A.card ≤ (Fintype.card α ^ Fintype.card R * 2^Fintype.card E) * (Fintype.card α-V.card).factorial := by
  classical
  let direction (p : Equiv.Perm α) (e : E) : Bool := decide (p (target e)=step true (p (source e)))
  let obs (p : Equiv.Perm α) : (R→α) × (E→Bool) := (fun r => p (root r),direction p)
  have readDir (p : Equiv.Perm α) (hp : p∈A) (e : E) :
      p (target e) = step (direction p e) (p (source e)) := by
    by_cases h : p (target e)=step true (p (source e))
    · simp [direction,h]
    · simpa [direction,h] using (obeys p hp e).resolve_right h
  have bound := bounded_by_record V A obs (by
    intro p hp q hq same
    apply propagate (fun x => p x=q x)
    · intro r
      exact congrArg (fun o : (R→α) × (E→Bool) => o.1 r) same
    · intro e h
      have dir : direction p e=direction q e := congrArg (fun o : (R→α) × (E→Bool) => o.2 e) same
      rw [readDir p hp e,readDir q hq e,dir,h])
  simpa [Fintype.card_prod,Fintype.card_fun] using bound

end SeatingObservationFibers

namespace SeatingEdgeRuns
open Finset SeatingEdgeEvents OMA.S_oeis_a393831 Fin.NatCast

variable {n : ℕ} [NeZero n]

theorem next_eq_add (x : Fin n) : next x=x+1 := by
  apply Fin.ext
  change (x.val+1)%n = (x.val+(1%n))%n
  simp

private theorem injective_next : Function.Injective (next (n:=n)) := by
  intro x y h
  simpa only [next_eq_add,add_left_inj] using h

def touched (D : Finset (Fin n)) := D ∪ D.image next

noncomputable def compatible (D : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) := by
  classical exact univ.filter fun p => ∀ x∈D, Adjacent (p x) (p (next x))

/-- Removing an edge breaks the circle. Labels propagate from each touched vertex without
an incoming marked edge, using the successor rule on every marked edge. -/
private theorem marked_induction (D : Finset (Fin n)) (gap : Fin n) (free : gap∉D)
    (P : Fin n → Prop) (root : ∀ x∈touched D \ D.image next, P x)
    (edge : ∀ x∈D, P x → P (next x)) : ∀ x∈touched D, P x := by
  have outside (x : Fin n) (hx : x∉D) : next x∉D.image next := by
    intro bad
    obtain ⟨y,hy,eq⟩ := mem_image.mp bad
    exact hx (injective_next eq ▸ hy)
  have first : next gap∈touched D → P (next gap) := fun h =>
    root _ (mem_sdiff.mpr ⟨h,outside gap free⟩)
  have succ (x : Fin n) (known : x∈touched D → P x) (h : next x∈touched D) : P (next x) := by
    by_cases inD : x∈D
    · exact edge _ inD (known (mem_union_left _ inD))
    · exact root _ (mem_sdiff.mpr ⟨h,outside x inD⟩)
  have travel (k : ℕ) : next gap+(k:Fin n) ∈ touched D → P (next gap+(k:Fin n)) := by
    induction k with
    | zero => simpa using first
    | succ k ih =>
      simpa only [next_eq_add,Nat.cast_succ,add_assoc] using succ (next gap+(k:Fin n)) ih
  intro x hx
  have endeq : next gap+(((x-next gap).val:ℕ):Fin n)=x := by
    rw [Fin.cast_val_eq_self]; abel
  exact endeq ▸ travel (x-next gap).val (endeq.symm ▸ hx)

/-- A marked set of s edges touches v vertices. Its compatible permutations can be
encoded by v-s root images, s signs, and an arbitrary permutation of the rest. -/
theorem bound (D : Finset (Fin n)) (gap : Fin n) (free : gap∉D) :
    (compatible D).card ≤ n^((touched D).card-D.card)*2^D.card*(n-(touched D).card).factorial := by
  classical
  let roots := touched D \ D.image next
  let step (t : Bool) (y : Fin n) := if t then y-1 else y+1
  have lim := SeatingObservationFibers.forest_bound (R:=↥roots) (E:=↥D) (touched D) (compatible D)
    (fun x => x.val) (fun e => e.val) (fun e => next e.val) step (by
      intro P hr he
      exact marked_induction D gap free P (fun x hx => hr ⟨x,hx⟩) (fun x hx => he ⟨x,hx⟩)) (by
      intro p hp e
      have adj := (Finset.mem_filter.mp hp).2 e.val e.property
      rcases adj.2 with fwd|bwd
      · left
        have h : next (p e.val)=p (next e.val) := Fin.ext fwd
        simpa [step,next_eq_add] using h.symm
      · right
        have h : next (p (next e.val))=p e.val := Fin.ext bwd
        change p (next e.val)=p e.val-1
        apply eq_sub_iff_add_eq.mpr
        simpa only [next_eq_add] using h)
  have rcard : roots.card=(touched D).card-D.card := by
    have sub : D.image next ⊆ touched D := subset_union_right
    rw [show roots=touched D \ D.image next from rfl,card_sdiff_of_subset sub,
      card_image_of_injective _ injective_next]
  simpa [Fintype.card_coe,rcard] using lim

end SeatingEdgeRuns

namespace SeatingEdgeMoments
open Finset SeatingEdgeEvents SeatingEdgeRuns OMA.S_oeis_a393831
open scoped Classical

private theorem numeric_bound {n s v : ℕ} (room : 4*s≤n) (small : s≤v) (large : v≤2*s) :
    n.choose s * (s.factorial * (n^(v-s)*2^s*(n-v).factorial)) ≤ 8^s*n.factorial := by
  have fall : n.choose s*s.factorial ≤ n^s := by
    rw [Nat.mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have whole : n^v ≤ 2^v*n.descFactorial v := by
    calc
      _ ≤ (2*(n+1-v))^v := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow .. 
      _ ≤ 2^v*n.descFactorial v := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
  have signs : 2^v*2^s ≤ 8^s := by
    calc
      _ = 2^(v+s) := (pow_add ..).symm
      _ ≤ 2^(3*s) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8^s := by rw [pow_mul]; rfl
  have vlen : v≤n := by omega
  calc
    _ = (n.choose s*s.factorial)*n^(v-s)*2^s*(n-v).factorial := by ring
    _ ≤ (n^s*n^(v-s))*2^s*(n-v).factorial := by gcongr
    _ = n^v*2^s*(n-v).factorial := by rw [←pow_add,show s+(v-s)=v by omega]
    _ ≤ (2^v*n.descFactorial v)*2^s*(n-v).factorial := by gcongr
    _ = (2^v*2^s)*((n-v).factorial*n.descFactorial v) := by ring
    _ ≤ _ := by rw [Nat.factorial_mul_descFactorial vlen]; gcongr

variable {n : ℕ} [NeZero n]

private theorem choices (s : ℕ) (p : Equiv.Perm (Fin n)) :
    (bad p).choose s = ∑ D ∈ (univ : Finset (Fin n)).powersetCard s,
      if ∀ x∈D, Adjacent (p x) (p (next x)) then 1 else 0 := by
  classical
  let B : Finset (Fin n) := univ.filter fun x => Adjacent (p x) (p (next x))
  have eq : B.powersetCard s = (univ.powersetCard s).filter
      (fun D : Finset (Fin n) => ∀ x∈D, Adjacent (p x) (p (next x))) := by
    ext D
    simp only [mem_powersetCard,mem_filter,subset_univ,true_and]
    constructor
    · rintro ⟨sub,sz⟩
      exact ⟨sz,fun x hx => (mem_filter.mp (sub hx)).2⟩
    · rintro ⟨sz,ap⟩
      exact ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,ap x hx⟩,sz⟩
  change B.card.choose s=_
  rw [←card_powersetCard,eq]
  simp

theorem all_choices (s : ℕ) :
    (∑ p : Equiv.Perm (Fin n), (bad p).choose s) =
      ∑ D ∈ (univ : Finset (Fin n)).powersetCard s, (compatible D).card := by
  classical
  simp_rw [choices]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  simp [compatible]

/-- Uniform factorial bound for edge inclusion–exclusion in the catalogue permutations. -/
theorem moment {s : ℕ} (room : 4*s≤n) :
    (∑ p : Equiv.Perm (Fin n), ((bad p).choose s:ℝ))/n.factorial ≤ (8:ℝ)^s/s.factorial := by
  classical
  let F := (univ : Finset (Fin n)).powersetCard s
  have cf : F.card=n.choose s := by simp [F,card_powersetCard]
  have one (D : Finset (Fin n)) (h : D∈F) :
      n.choose s*(s.factorial*(compatible D).card) ≤ 8^s*n.factorial := by
    have sz : D.card=s := (mem_powersetCard.mp h).2
    have hn := NeZero.pos n
    obtain ⟨g,_,gap⟩ := exists_mem_notMem_of_card_lt_card (s:=D) (t:=univ)
      (by simp only [card_univ,Fintype.card_fin,sz]; omega)
    have lim := bound D g gap
    have im : (D.image next).card=s :=
      (card_image_of_injective _ (fun x y e => by simpa only [next_eq_add,add_left_inj] using e)).trans sz
    have vlow : s≤(touched D).card := sz ▸ (card_le_card (show D⊆touched D from subset_union_left))
    have vhigh : (touched D).card≤2*s := by
      have hi := card_union_le D (D.image next)
      unfold touched
      omega
    rw [sz] at lim
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lim)).trans (numeric_bound room vlow vhigh)
  have big : n.choose s*(s.factorial*∑ D∈F,(compatible D).card) ≤ n.choose s*(8^s*n.factorial) := by
    calc
      _ = ∑ D∈F, n.choose s*(s.factorial*(compatible D).card) := by simp [mul_sum]
      _ ≤ ∑ _ ∈ F, 8^s*n.factorial := sum_le_sum one
      _ = _ := by simp [cf]
  have nat := Nat.le_of_mul_le_mul_left big (Nat.choose_pos (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have nat' : (∑ p : Equiv.Perm (Fin n), (bad p).choose s)*s.factorial ≤ 8^s*n.factorial := by
    rw [all_choices,Nat.mul_comm _ s.factorial]
    exact nat
  exact_mod_cast nat'

end SeatingEdgeMoments

open SeatingEdgeEvents

private noncomputable def orderedBad {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact ((univ : Finset (Fin n × Fin n)).filter
    (fun e => e.1 < e.2 ∧ Adjacent e.1 e.2 ∧ Adjacent (p e.1) (p e.2))).card

/-- Every preserved edge ordered by its endpoints comes from a preserved circular step. -/
private theorem orderedBad_le {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) :
    orderedBad p ≤ bad p := by
  classical
  let B : Finset (Fin n) := univ.filter (fun x => Adjacent (p x) (p (next x)))
  let edge (x : Fin n) : Fin n × Fin n :=
    if x < next x then (x, next x) else (next x, x)
  have hsub : (univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ Adjacent e.1 e.2 ∧ Adjacent (p e.1) (p e.2))) ⊆ B.image edge := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hlt, hadj, himage⟩ : x < y ∧ Adjacent x y ∧ Adjacent (p x) (p y) :=
      (mem_filter.mp hxy).2
    apply mem_image.mpr
    rcases hadj.2 with h | h
    · have hnext : next x = y := Fin.ext h
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [hnext] using himage
      · simp only [edge, hnext, if_pos hlt]
    · have hnext : next y = x := Fin.ext h
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [hnext] using adjacent_symm himage
      · simp only [edge, hnext, if_neg (not_lt_of_ge hlt.le)]
  exact (card_le_card hsub).trans card_image_le

private theorem scaledMoment {n s : ℕ} [NeZero n] (room : 4 * s ≤ n) :
    Real.exp 3 / (n.factorial : ℝ) *
        ∑ p ∈ (univ.filter (fun p : Equiv.Perm (Fin n) => ∀ x, p x ≠ x)),
          ((orderedBad p).choose s : ℝ) ≤
      Real.exp 3 * ((8 : ℝ) ^ s / s.factorial) := by
  classical
  let D := univ.filter (fun p : Equiv.Perm (Fin n) => ∀ x, p x ≠ x)
  have hsum : (∑ p ∈ D, ((orderedBad p).choose s : ℝ)) ≤
      ∑ p : Equiv.Perm (Fin n), ((bad p).choose s : ℝ) := by
    calc
      _ ≤ ∑ p ∈ D, ((bad p).choose s : ℝ) :=
        sum_le_sum (fun p _ => by exact_mod_cast Nat.choose_le_choose s (orderedBad_le p))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => by positivity)
  calc
    _ ≤ Real.exp 3 / (n.factorial : ℝ) *
          ∑ p : Equiv.Perm (Fin n), ((bad p).choose s : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.exp 3 * ((∑ p : Equiv.Perm (Fin n), ((bad p).choose s : ℝ)) / n.factorial) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SeatingEdgeMoments.moment room) (by positivity)

theorem eventually_scaledMoment : H1 := by
  classical
  have hlim : Tendsto (fun s : ℕ => Real.exp 3 / 2 * ((16 : ℝ) ^ s / s.factorial))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (16 : ℝ)).const_mul (Real.exp 3 / 2)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  unfold H1
  refine eventually_atTop.mpr ⟨(max 8 k) ^ 2, fun n hn => ?_⟩
  let m := n.sqrt
  have hm : max 8 k ≤ m := Nat.le_sqrt'.mpr hn
  have h8 : 8 ≤ m := (le_max_left 8 k).trans hm
  have hk' : k ≤ m + 1 := (le_max_right 8 k).trans (hm.trans (Nat.le_succ m))
  have hsq : m * m ≤ n := Nat.sqrt_le n
  have hmul : 8 * m ≤ m * m := Nat.mul_le_mul_right m h8
  have room : 4 * (m + 1) ≤ n := by omega
  let : NeZero n := ⟨by omega⟩
  have hp : (1 / 2 : ℝ) ^ m * 16 ^ m = 8 ^ m := by
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ Real.exp 3 * ((8 : ℝ) ^ (m + 1) / (m + 1).factorial) := scaledMoment room
    _ = (1 / 2 : ℝ) ^ m *
        (Real.exp 3 / 2 * ((16 : ℝ) ^ (m + 1) / (m + 1).factorial)) := by
      rw [pow_succ (8 : ℝ), pow_succ (16 : ℝ), ← hp]
      ring
    _ ≤ (1 / 2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left (hk _ hk').le (by positivity)
    _ = _ := mul_one _

end OMA.R_oeis_a393831_R2.H1Proof

theorem OMA.solution : OMA.R_oeis_a393831_R2.H1 :=
  OMA.R_oeis_a393831_R2.H1Proof.eventually_scaledMoment
