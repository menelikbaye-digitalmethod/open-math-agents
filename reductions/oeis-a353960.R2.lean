import OMAStatements.S_oeis_a353960

/-!
# Visit counts in David James Sycamore's sequence

The first visit to x leads to x divided by its number of divisors, rounded
down. On a later visit the next value is x times the visit rank. Every value
has finitely many occurrences, and the orbit tends to infinity.

Counting the two types of predecessors separately gives an exact formula
for the infinite orbit. The proposed formula holds for every target if and
only if every positive integer occurs. The first 453 terms include all
positive quotient preimages of the targets from 1 through 10. The endpoint
counts in the file concern the infinite orbit.

Source: OEIS A353960, https://oeis.org/A353960 .
The catalog statement is by Sudharsan Rajendiran, PR #83154.
PR #128538 by @josephabickel separates finiteness and the proposed formula.
-/

namespace Sycamore

/-- Pair each divisor above t with its complementary divisor, at most j/t. -/
theorem divisor_count_upper (j t : ℕ) (jp : 0<j) (tp : 0<t) :
    j.divisors.card ≤ t+j/t := by
  let A := Finset.Icc 1 t
  let B := (Finset.Icc 1 (j/t)).image (fun q => j/q)
  have h : j.divisors ⊆ A ∪ B := by
    intro x hx
    have xp := Nat.pos_of_mem_divisors hx
    have dvd := Nat.dvd_of_mem_divisors hx
    by_cases low : x≤t
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨xp,low⟩)
    have qpos := Nat.div_pos (Nat.le_of_dvd jp dvd) xp
    have small : j/x ≤ j/t := Nat.div_le_div_left (by omega : t≤x) tp
    apply Finset.mem_union_right _
    apply Finset.mem_image.mpr
    refine ⟨j/x,Finset.mem_Icc.mpr ⟨qpos,small⟩,?_⟩
    apply Nat.eq_of_mul_eq_mul_right qpos
    rw [Nat.div_mul_cancel (Nat.div_dvd_of_dvd dvd),Nat.mul_div_cancel' dvd]
  have x := Finset.card_le_card h
  have y := Finset.card_union_le A B
  have ac : A.card=t := by simp [A]
  have bc : B.card ≤ j/t := Finset.card_image_le.trans (by simp)
  omega

/-- Every preimage of m under j ↦ ⌊j/τ(j)⌋ lies below 4(m+1)². -/
theorem preimage_bound (m j : ℕ) (jp : 0<j) (eq : j/j.divisors.card=m) : j<4*(m+1)^2 := by
  let c := j.divisors.card
  have cp : 0<c := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr jp.ne'⟩
  have upper : j < (m+1)*c := (Nat.div_lt_iff_lt_mul cp).mp (by change j/j.divisors.card < m+1; omega)
  let t := 2*(m+1)
  have bound : c ≤ t+j/t := divisor_count_upper j t jp (by dsimp [t]; omega)
  have mult := Nat.mul_le_mul_left (m+1) bound
  have div := Nat.div_mul_le_self j t
  dsimp only [t] at mult div
  nlinarith only [upper,mult,div]

theorem finite_preimage (m : ℕ) : Set.Finite {j : ℕ | 0<j ∧ j/j.divisors.card=m} := by
  apply (Set.finite_lt_nat (4*(m+1)^2)).subset
  intro j h
  exact preimage_bound m j h.1 h.2

end Sycamore

namespace Sycamore

variable (f : ℕ → ℕ) (h : ℕ → ℕ → ℕ)
variable (counts : ∀ x n, h x n = ((Finset.range n).filter (fun i => f i=x)).card)
include counts

theorem count_step (x n : ℕ) : h x (n+1)=h x n+if f n=x then 1 else 0 := by
  rw [counts,counts,Finset.range_add_one,Finset.filter_insert]
  split <;> simp_all

theorem count_mono (x : ℕ) : Monotone (h x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [count_step f h counts]
  omega

theorem rank_pos (i : ℕ) : 0<h (f i) (i+1) := by
  rw [count_step f h counts,if_pos rfl]
  omega

theorem rank_strict {x i j : ℕ} (lt : i<j) (hit : f j=x) :
    h x (i+1)<h x (j+1) := by
  have le := count_mono f h counts x (show i+1≤j by omega)
  rw [count_step f h counts x j,if_pos hit]
  omega

theorem rank_injective {i j : ℕ} (value : f i=f j)
    (rank : h (f i) (i+1)=h (f j) (j+1)) : i=j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact ((rank_strict f h counts lt value.symm).ne (by simpa only [value] using rank)).elim
  · exact eq
  · exact ((rank_strict f h counts lt value).ne (by simpa only [value] using rank.symm)).elim

theorem hit_before (x n d : ℕ) (dp : 0<d) (le : d≤h x n) :
    ∃ i<n, f i=x ∧ h x (i+1)=d := by
  induction n with
  | zero => simp [counts] at le; omega
  | succ n ih =>
    by_cases old : d≤h x n
    · obtain ⟨i,lt,hit,rank⟩ := ih old
      exact ⟨i,by omega,hit,rank⟩
    have st := count_step f h counts x n
    by_cases hit : f n=x
    · rw [if_pos hit] at st
      exact ⟨n,by omega,hit,by omega⟩
    · rw [if_neg hit] at st
      omega

theorem rank_le_total (x n : ℕ) (fin : Set.Finite {i : ℕ | f i=x}) :
    h x n ≤ Set.ncard {i : ℕ | f i=x} := by
  rw [counts,←Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun i hi => (Finset.mem_filter.mp hi).2) fin

theorem rank_surjective (x d : ℕ) (fin : Set.Finite {i : ℕ | f i=x})
    (pos : 0<d) (le : d≤Set.ncard {i : ℕ | f i=x}) :
    ∃ i, f i=x ∧ h x (i+1)=d := by
  obtain ⟨N,large⟩ := fin.bddAbove
  have covered : {i : ℕ | f i=x} ⊆ (↑((Finset.range (N+1)).filter (fun i => f i=x)) : Set ℕ) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (large hi)),hi⟩
  have needed := le.trans (Set.ncard_le_ncard covered (Finset.finite_toSet _))
  rw [Set.ncard_coe_finset,←counts] at needed
  obtain ⟨i,_,hit,rank⟩ := hit_before f h counts x (N+1) d pos needed
  exact ⟨i,hit,rank⟩

end Sycamore

namespace Sycamore

variable (f : ℕ → ℕ) (h : ℕ → ℕ → ℕ)
variable (counts : ∀ x n, h x n = ((Finset.range n).filter (fun i => f i=x)).card)
variable (pos : ∀ i, 0<f i)
variable (step : ∀ i, f (i+1)=if 1<h (f i) (i+1) then h (f i) (i+1)*f i else f i/(f i).divisors.card)
include counts pos step

/-- First visits sending a term to m correspond exactly to the visited
preimages of m under the divisor-count quotient. -/
theorem first_bijection (m : ℕ) : Set.BijOn f
    {i : ℕ | f (i+1)=m ∧ h (f i) (i+1)≤1}
    {x : ℕ | (0<x ∧ x/x.divisors.card=m) ∧ x ∈ Set.range f} := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨val,rank⟩ := hi
    rw [step,if_neg (by omega)] at val
    exact ⟨⟨pos i,val⟩,i,rfl⟩
  · intro i hi j hj eq
    have pi := rank_pos f h counts i
    have pj := rank_pos f h counts j
    obtain ⟨_,ai⟩ := hi
    obtain ⟨_,aj⟩ := hj
    exact rank_injective f h counts eq (by omega)
  · rintro x ⟨⟨_,eq⟩,j,rfl⟩
    obtain ⟨i,_,hit,rank⟩ := hit_before f h counts (f j) (j+1) 1 (by decide) (rank_pos f h counts j)
    refine ⟨i,⟨?_,by simp [hit,rank]⟩,hit⟩
    rw [step,hit,rank,if_neg (by decide : ¬1<1)]
    exact eq

omit pos in
/-- Distinct repeat events ending at m have distinct occurrence ranks:
the divisor d and the equation d*f(i)=m recover the predecessor. -/
theorem repeat_injective (m : ℕ) : Set.InjOn (fun i => h (f i) (i+1))
    {i : ℕ | f (i+1)=m ∧ 1<h (f i) (i+1)} := by
  rintro i ⟨vi,ri⟩ j ⟨vj,rj⟩ eq
  dsimp only at eq
  rw [step,if_pos ri] at vi
  rw [step,if_pos rj,←eq] at vj
  have same := Nat.eq_of_mul_eq_mul_left (show 0<h (f i) (i+1) by omega) (vi.trans vj.symm)
  exact rank_injective f h counts same eq

omit counts in
theorem repeat_range (m : ℕ) (i : ℕ) (val : f (i+1)=m) (rank : 1<h (f i) (i+1)) :
    h (f i) (i+1) ∣ m ∧ h (f i) (i+1) ≤ m ∧ m/h (f i) (i+1)=f i := by
  rw [step,if_pos rank] at val
  refine ⟨⟨f i,val.symm⟩,?_,?_⟩
  · rw [←val]; exact Nat.le_mul_of_pos_right _ (pos i)
  · rw [←val,Nat.mul_div_cancel_left _ (by omega)]

theorem finite_events (m : ℕ) : Set.Finite {i : ℕ | f (i+1)=m} := by
  let A := {i : ℕ | f (i+1)=m ∧ h (f i) (i+1)≤1}
  let B := {i : ℕ | f (i+1)=m ∧ 1<h (f i) (i+1)}
  have bij := first_bijection f h counts pos step m
  have fa : A.Finite := (finite_preimage m).of_injOn (f:=f) (fun _ hi => (bij.mapsTo hi).1) bij.injOn
  have fb : B.Finite := (Set.finite_le_nat m).of_injOn (f:=fun i => h (f i) (i+1))
    (fun i hi => (repeat_range f h pos step m i hi.1 hi.2).2.1) (repeat_injective f h counts step m)
  apply (fa.union fb).subset
  intro i hit
  by_cases less : h (f i) (i+1)≤1
  · exact Or.inl ⟨hit,less⟩
  · exact Or.inr ⟨hit,by omega⟩

theorem finite_fibers (m : ℕ) : Set.Finite {i : ℕ | f i=m} := by
  have fin := ((finite_events f h counts pos step m).image (fun i => i+1)).insert 0
  apply fin.subset
  intro i hit
  cases i with
  | zero => exact Set.mem_insert .. 
  | succ i => exact Set.mem_insert_of_mem _ ⟨i,hit,rfl⟩

end Sycamore

namespace Sycamore

variable (f : ℕ → ℕ) (h : ℕ → ℕ → ℕ)
variable (counts : ∀ x n, h x n = ((Finset.range n).filter (fun i => f i=x)).card)
variable (pos : ∀ i, 0<f i)
variable (step : ∀ i, f (i+1)=if 1<h (f i) (i+1) then h (f i) (i+1)*f i else f i/(f i).divisors.card)
include counts pos step

/-- A repeat event with rank d occurs exactly once for each admissible
divisor d. The prerequisite is that m/d has at least d visits. -/
theorem repeat_bijection (m : ℕ) (mp : 0 < m) :
    Set.BijOn (fun i => h (f i) (i+1)) {i : ℕ | f (i+1)=m ∧ 1<h (f i) (i+1)}
      (↑(m.divisors.filter (fun d => 1<d ∧ d≤Set.ncard {i : ℕ | f i=m/d})) : Set ℕ) := by
  refine ⟨?_,repeat_injective f h counts step m,?_⟩
  · intro i hi
    obtain ⟨val,rank⟩ := hi
    obtain ⟨divides,_,eq⟩ := repeat_range f h pos step m i val rank
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨divides,mp.ne'⟩,rank,?_⟩
    rw [eq]
    exact rank_le_total f h counts (f i) (i+1) (finite_fibers f h counts pos step (f i))
  · intro d hd
    obtain ⟨mem,large,covered⟩ := Finset.mem_filter.mp hd
    have divides := Nat.dvd_of_mem_divisors mem
    obtain ⟨i,val,rank⟩ := rank_surjective f h counts (m/d) d (finite_fibers f h counts pos step _) (by omega) covered
    have same : h (f i) (i+1)=d := by rwa [val]
    refine ⟨i,⟨?_,by omega⟩,same⟩
    rw [step,same,if_pos large,val,Nat.mul_div_cancel' divides]

theorem incoming_count (m : ℕ) (mp : 0 < m) :
    Set.ncard {i : ℕ | f (i+1)=m} =
      Set.ncard {x : ℕ | (0<x ∧ x/x.divisors.card=m) ∧ x ∈ Set.range f} +
        (m.divisors.filter (fun d => 1<d ∧ d≤Set.ncard {i : ℕ | f i=m/d})).card := by
  let A := {i : ℕ | f (i+1)=m ∧ h (f i) (i+1)≤1}
  let B := {i : ℕ | f (i+1)=m ∧ 1<h (f i) (i+1)}
  have partition : {i : ℕ | f (i+1)=m}=A∪B := by
    ext i
    change f (i+1)=m ↔ (_ ∧ _≤1) ∨ (_ ∧ 1<_)
    omega
  have disj : Disjoint A B := Set.disjoint_left.mpr (fun i ha hb => (show h (f i) (i+1)≤1 from ha.2).not_gt hb.2)
  have finite := finite_events f h counts pos step m
  have fa : A.Finite := finite.subset (fun _ hi => hi.1)
  have fb : B.Finite := finite.subset (fun _ hi => hi.1)
  rw [partition,Set.ncard_union_eq disj fa fb,(first_bijection f h counts pos step m).ncard_eq,
    (repeat_bijection f h counts pos step m mp).ncard_eq,Set.ncard_coe_finset]

theorem all_visits_count (m : ℕ) (mp : 0 < m) :
    Set.ncard {i : ℕ | f i=m} =
      Set.ncard {x : ℕ | (0<x ∧ x/x.divisors.card=m) ∧ x ∈ Set.range f} +
      (m.divisors.filter (fun d => 1<d ∧ d≤Set.ncard {i : ℕ | f i=m/d})).card +
      (if f 0=m then 1 else 0) := by
  let A := {i : ℕ | f (i+1)=m}
  let S := (fun i : ℕ => i+1) '' A
  have sz : S.ncard=A.ncard := Set.ncard_image_of_injective _ (fun a b eq => Nat.succ_injective eq)
  have later : ∀ i : ℕ, i+1 ∈ S ↔ f (i+1)=m := by
    intro i
    constructor
    · rintro ⟨j,hj,eq⟩
      have eq' : j=i := Nat.succ_injective eq
      exact eq' ▸ hj
    · exact fun hi => ⟨i,hi,rfl⟩
  rw [←incoming_count f h counts pos step m mp]
  by_cases init : f 0=m
  · have eq : {i : ℕ | f i=m}=insert 0 S := by
      ext i
      cases i with
      | zero => simp [init]
      | succ i => simp [later]
    rw [eq,if_pos init,Set.ncard_insert_of_notMem (by rintro ⟨j,_,eq⟩; exact Nat.succ_ne_zero j eq) ((finite_events f h counts pos step m).image _),sz]
  · have eq : {i : ℕ | f i=m}=S := by
      ext i
      cases i with
      | zero =>
        constructor
        · exact fun hi => (init hi).elim
        · rintro ⟨j,_,eq⟩; exact (Nat.succ_ne_zero j eq).elim
      | succ i => exact (later i).symm
    rw [eq,if_neg init,Nat.add_zero,sz]

end Sycamore

namespace Sycamore
open OMA.S_oeis_a353960

/-- The stored list contains exactly the first n+1 catalog entries. -/
theorem list_histogram (n x : ℕ) : (terms n).count x =
    ((Finset.range (n+1)).filter (fun i => a (i+1)=x)).card := by
  induction n with
  | zero =>
    by_cases one : x=1
    · subst x; decide
    · have ne : 1≠x := Ne.symm one
      simp [terms,a,Finset.range_one,Finset.filter_singleton,ne]
  | succ n ih =>
    have eq : a (n+1+1)=OMA.S_oeis_a353960.next (terms n) := by simp [a,terms]
    rw [terms,List.count_append,ih,@Finset.range_add_one (n+1),Finset.filter_insert]
    by_cases hit : a (n+1+1)=x <;> simp [←eq,hit]

theorem catalog_step (i : ℕ) :
    a (i+1+1)=if 1<((Finset.range (i+1)).filter (fun k => a (k+1)=a (i+1))).card
      then ((Finset.range (i+1)).filter (fun k => a (k+1)=a (i+1))).card*a (i+1)
      else a (i+1)/(a (i+1)).divisors.card := by
  have eq : a (i+1+1)=OMA.S_oeis_a353960.next (terms i) := by simp [a,terms]
  rw [eq]
  unfold OMA.S_oeis_a353960.next
  have last : (terms i).getLastD 0=a (i+1) := by simp [a]
  rw [last]
  dsimp only
  rw [list_histogram]

theorem catalog_positive (i : ℕ) : 0<a (i+1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [catalog_step]
    split
    · exact Nat.mul_pos (by omega) ih
    · exact Nat.div_pos (Nat.card_divisors_le_self _) (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr ih.ne'⟩)

theorem shift_bijection (m : ℕ) :
    Set.BijOn (fun i : ℕ => i+1) {i : ℕ | a (i+1)=m} {n : ℕ | 1≤n ∧ a n=m} := by
  refine ⟨fun i hi => ⟨Nat.succ_pos i,hi⟩,fun i _ j _ eq => Nat.succ_injective eq,?_⟩
  rintro n ⟨pos,val⟩
  exact ⟨n-1,by change a (n-1+1)=m; rwa [Nat.sub_add_cancel pos],Nat.sub_add_cancel pos⟩

end Sycamore

namespace Sycamore
open OMA.S_oeis_a353960

theorem finite_occurrences (m : ℕ) : Set.Finite {n : ℕ | 1≤n ∧ a n=m} := by
  apply (shift_bijection m).finite_iff_finite.mp
  exact finite_fibers (fun i => a (i+1)) _ (fun _ _ => rfl) catalog_positive catalog_step m

/-- The numerical sequence tends to infinity, even though individual
steps can drop sharply after a first visit. -/
theorem escapes : Filter.Tendsto a Filter.atTop Filter.atTop := by
  rw [←Nat.cofinite_eq_atTop]
  apply Filter.Tendsto.cofinite_of_finite_preimage_singleton
  intro m
  apply ((finite_occurrences m).insert 0).subset
  intro i hit
  cases i with
  | zero => exact Set.mem_insert .. 
  | succ i => exact Set.mem_insert_of_mem _ ⟨Nat.succ_pos i,hit⟩

/-- Exact occurrence count, including the initial term. Any deviation
from the proposed formula consists exactly of unvisited quotient preimages. -/
theorem count_formula (m : ℕ) (mp : 0 < m) :
    C m=Set.ncard {x : ℕ | (0<x ∧ x/x.divisors.card=m) ∧ ∃ i : ℕ, a (i+1)=x}+
      (m.divisors.filter (fun d => 1<d ∧ d≤C (m/d))).card+(if m=1 then 1 else 0) := by
  have card (x : ℕ) : Set.ncard {i : ℕ | a (i+1)=x}=C x := (shift_bijection x).ncard_eq
  have eq := all_visits_count (fun i => a (i+1)) _ (fun _ _ => rfl) catalog_positive catalog_step m mp
  change Set.ncard {i : ℕ | a (i+1)=m}=_ at eq
  simp only [card] at eq
  have init : a (0+1)=1 := rfl
  by_cases one : m=1
  · simpa only [Set.mem_range,init,if_pos one,if_pos one.symm] using eq
  · simpa only [Set.mem_range,init,if_neg one,if_neg (Ne.symm one)] using eq

theorem all_preimages_iff (m : ℕ) (hm : 2 ≤ m) :
    (C m=A125057 m+(m.divisors.filter (fun d => 1<d ∧ d≤C (m/d))).card) ↔
      ∀ x : ℕ, 0<x → x/x.divisors.card=m → ∃ i : ℕ, a (i+1)=x := by
  let P := {x : ℕ | 0<x ∧ x/x.divisors.card=m}
  let Q := {x : ℕ | (0<x ∧ x/x.divisors.card=m) ∧ ∃ i : ℕ, a (i+1)=x}
  have incl : Q ⊆ P := fun _ hx => hx.1
  have form := count_formula m (by omega)
  rw [if_neg (by omega : m≠1),Nat.add_zero] at form
  change C m=Q.ncard+_ at form
  change (C m=P.ncard+_) ↔ _
  rw [form,Nat.add_right_cancel_iff]
  constructor
  · intro eq x xp pre
    have sets : Q=P := Set.eq_of_subset_of_ncard_le incl eq.ge (finite_preimage m)
    have mem : x ∈ P := ⟨xp,pre⟩
    rw [←sets] at mem
    exact mem.2
  · intro cover
    have eq : Q=P := Set.Subset.antisymm incl (fun x hx => ⟨hx,cover x hx.1 hx.2⟩)
    rw [eq]

/-- Every positive preimage of 1 has already occurred by the sixteenth
term. The strict preimage bound reduces this to a small finite check. -/
theorem cover_low_quotient (x : ℕ) (xp : 0<x) (small : x/x.divisors.card=1) :
    ∃ i : ℕ, a (i+1)=x := by
  have size := preimage_bound 1 x xp small
  have table : ∀ n : Fin 16, 0<n.val → n.val/n.val.divisors.card=1 →
      ∃ i : Fin 16, a (i.val+1)=n.val := by decide +kernel
  obtain ⟨i,hit⟩ := table ⟨x,by omega⟩ xp small
  exact ⟨i.val,hit⟩

/-- Sycamore's full formula is equivalent to the orbit visiting every
positive integer. Both directions use the actual catalog definitions. -/
theorem conjecture_iff_coverage : (type_of% @OMA.S_oeis_a353960.main) ↔
    ∀ x : ℕ, 0<x → ∃ i : ℕ, a (i+1)=x := by
  constructor
  · intro conjecture x xp
    have positive := Nat.div_pos (Nat.card_divisors_le_self x) (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr xp.ne'⟩)
    by_cases low : x/x.divisors.card=1
    · exact cover_low_quotient x xp low
    have hm : 2≤x/x.divisors.card := by omega
    exact (all_preimages_iff _ hm).mp (conjecture _ hm).2 x xp rfl
  · intro cover m hm
    exact ⟨finite_occurrences m,(all_preimages_iff m hm).mpr (fun x xp _ => cover x xp)⟩

end Sycamore

namespace Sycamore
open OMA.S_oeis_a353960

theorem first_count : C 1=6 := by
  let F : Finset ℕ := {1,2,3,4,6}
  have identify : {x : ℕ | (0<x ∧ x/x.divisors.card=1) ∧ ∃ i : ℕ, a (i+1)=x}=(↑F : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨⟨xp,quot⟩,_⟩
      have bd := preimage_bound 1 x xp quot
      have tab : ∀ z : Fin 16, 0<z.val → z.val/z.val.divisors.card=1 → z.val ∈ F := by decide +kernel
      exact tab ⟨x,by omega⟩ xp quot
    · intro hx
      have tab : ∀ y ∈ F, 0<y ∧ y/y.divisors.card=1 := by decide +kernel
      obtain ⟨pos,quot⟩ := tab x hx
      exact ⟨⟨pos,quot⟩,cover_low_quotient x pos quot⟩
  have h := count_formula 1 (by decide)
  rw [identify,Set.ncard_coe_finset,show F.card=5 by decide] at h
  simpa [Finset.filter_singleton] using h

theorem visit_from_repeat (m d : ℕ) (mp : 0 < m) (divides : d ∣ m)
    (large : 1<d) (enough : d≤C (m/d)) : ∃ i : ℕ, a (i+1)=m := by
  have B := repeat_bijection (fun i => a (i+1)) _ (fun _ _ => rfl) catalog_positive catalog_step m mp
  have total : Set.ncard {i : ℕ | a (i+1)=m/d}=C (m/d) := (shift_bijection _).ncard_eq
  obtain ⟨i,hi,_⟩ := B.surjOn (a:=d) (Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨divides,mp.ne'⟩,large,by simpa only [total] using enough⟩)
  exact ⟨i+1,hi.1⟩

/-- Above 6, a prime occurs only through a first visit to one of its quotient
preimages. The only proper divisor predecessor would be 1, which has six visits. -/
theorem prime_visit_iff (p : ℕ) (hp : p.Prime) (large : 6<p) :
    (∃ i : ℕ, a (i+1)=p) ↔ ∃ x : ℕ, (0<x ∧ x/x.divisors.card=p) ∧ ∃ i : ℕ, a (i+1)=x := by
  have no : (p.divisors.filter (fun d => 1<d ∧ d≤C (p/d)))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨mem,big,enough⟩ := Finset.mem_filter.mp hd
    have eq := (Nat.dvd_prime hp).mp (Nat.dvd_of_mem_divisors mem)
    rcases eq with rfl|rfl
    · omega
    · rw [Nat.div_self hp.pos,first_count] at enough
      omega
  have face := count_formula p hp.pos
  rw [no,Finset.card_empty,Nat.add_zero,if_neg hp.ne_one,Nat.add_zero] at face
  let A := {n : ℕ | 1≤n ∧ a n=p}
  let B := {x : ℕ | (0<x ∧ x/x.divisors.card=p) ∧ ∃ i : ℕ, a (i+1)=x}
  have fA : A.Finite := finite_occurrences p
  have fB : B.Finite := (finite_preimage p).subset (fun _ hx => hx.1)
  change A.ncard=B.ncard at face
  have eq : A.Nonempty ↔ B.Nonempty := by
    rw [←Set.ncard_pos fA,←Set.ncard_pos fB,face]
  constructor
  · rintro ⟨i,hit⟩
    exact eq.mp ⟨i+1,Nat.succ_pos i,hit⟩
  · intro h
    obtain ⟨i,ip,hit⟩ := eq.mpr h
    exact ⟨i-1,by rwa [Nat.sub_add_cancel ip]⟩

end Sycamore

namespace Sycamore
open OMA.S_oeis_a353960

theorem certified_tau (fs : List (ℕ × ℕ)) :
    let result := fs.foldr (fun (z : ℕ × ℕ) (s : ℕ × ℕ × Bool) =>
      (z.1^z.2*s.1,(z.2+1)*s.2.1,
       decide (z.1.Prime ∧ z.1.Coprime s.1) && s.2.2)) (1,1,true)
    result.2.2=true → result.1.divisors.card=result.2.1 := by
  induction fs with
  | nil => decide
  | cons z fs ih =>
    dsimp only [List.foldr_cons] at *
    rw [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨pr,cop⟩,tail⟩
    rw [(cop.pow_left _).card_divisors_mul,ih tail,Nat.divisors_prime_pow pr,Finset.card_map,Finset.card_range]

/-- Verify all possible inputs in an interval from their supplied prime powers. -/
theorem quotient_table (rows : List (List (ℕ × ℕ))) (lo k : ℕ) (wanted : List ℕ)
    (ok : (rows.foldr (fun (fs : List (ℕ × ℕ)) (tail : ℕ → Bool) (n : ℕ) =>
      let s := fs.foldr (fun (z : ℕ × ℕ) (s : ℕ × ℕ × Bool) =>
        (z.1^z.2*s.1,(z.2+1)*s.2.1,
         decide (z.1.Prime ∧ z.1.Coprime s.1) && s.2.2)) (1,1,true)
      (s.2.2 && decide (s.1=n ∧ (n/s.2.1≤k → n ∈ wanted))) && tail (n+1))
      (fun _ => true)) lo=true) :
    ∀ n : ℕ, lo≤n → n<lo+rows.length → n/n.divisors.card≤k → n ∈ wanted := by
  induction rows generalizing lo with
  | nil =>
    intro n h1 h2
    simp only [List.length_nil,Nat.add_zero] at h2
    omega
  | cons fs rows ih =>
    simp only [List.foldr_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨cert,num,cover⟩,tail⟩ := ok
    intro n lb ub small
    by_cases eq : n=lo
    · subst n
      have tau := certified_tau fs cert
      rw [num] at tau
      exact cover (by rwa [←tau])
    · apply ih (lo+1) tail n (by omega) _ small
      simp only [List.length_cons] at ub
      omega

end Sycamore

namespace Sycamore
open OMA.S_oeis_a353960

/-- An index bucket can contain other values. Filtering the bucket by the
value and the time recovers the exact rank once every index is in its bucket. -/
theorem indexed_prefix (N : ℕ) (f : ℕ → ℕ) (bucket : ℕ → Finset ℕ)
    (fac : ℕ → List (ℕ × ℕ)) (init : f 0=1)
    (cover : ∀ i<N, i ∈ bucket (f i))
    (steps : ∀ i : ℕ, i+1<N →
      let c := ((bucket (f i)).filter (fun j => j ≤ i ∧ f j=f i)).card
      (if 1<c then decide (f (i+1)=c*f i) else
        let s := (fac i).foldr (fun (z : ℕ × ℕ) (s : ℕ × ℕ × Bool) =>
          (z.1^z.2*s.1,(z.2+1)*s.2.1,decide (z.1.Prime ∧ z.1.Coprime s.1) && s.2.2))
          (1,1,true)
        s.2.2 && decide (s.1=f i ∧ f (i+1)=f i/s.2.1))=true) :
    ∀ i<N, a (i+1)=f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact (show a 1=1 from rfl).trans init.symm
    | succ i =>
      have old := ih i (by omega) (by omega)
      have eq : (Finset.range (i+1)).filter (fun j => a (j+1)=a (i+1)) =
          (bucket (f i)).filter (fun j => j ≤ i ∧ f j=f i) := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_range]
        constructor
        · rintro ⟨lt,hit⟩
          have v : f j=f i := (ih j lt (by omega)).symm.trans (hit.trans old)
          exact ⟨v ▸ cover j (by omega),by omega,v⟩
        · rintro ⟨_,le,hit⟩
          exact ⟨by omega,(ih j (by omega) (by omega)).trans (hit.trans old.symm)⟩
      rw [catalog_step,eq,old]
      have step := steps i hi
      dsimp only at step
      split
      next rep =>
        rw [if_pos rep] at step
        exact (of_decide_eq_true step).symm
      next rep =>
        rw [if_neg rep,Bool.and_eq_true,decide_eq_true_eq] at step
        obtain ⟨good,value,nxt⟩ := step
        have tau := certified_tau (fac i) good
        rw [value] at tau
        rw [tau,nxt]

theorem blocks_true (P : ℕ → Bool) (n b Q : ℕ) (pos : 0<b) (size : n≤Q*b)
    (verified : ∀ q : Fin Q, (List.range b).all (fun r =>
      decide (q.val*b+r<n) == false || P (q.val*b+r))=true) :
    ∀ i<n, P i=true := by
  intro i hi
  have fits : i/b < Q := (Nat.div_lt_iff_lt_mul pos).mpr (hi.trans_le size)
  have h := List.all_eq_true.mp (verified ⟨i/b,fits⟩) (i%b) (List.mem_range.mpr (Nat.mod_lt _ pos))
  simpa [show i/b*b+i%b=i by rw [Nat.mul_comm (i/b) b,Nat.div_add_mod],hi] using h

end Sycamore

namespace Sycamore
open OMA.S_oeis_a353960

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- Index buckets certify the finite orbit and its visit counts. Each factorization
is checked only on the first visit. The index of the last required term is 453. -/
theorem prefix_candidates : ∀ y ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35,36,38,39,40,42,44,45,48,50,52,54,56,60,63,64,66,70,72,78,80,84,90,96,108,120,126,144,168,180] : List ℕ), ∃ i : ℕ, a (i+1)=y := by
  let values : Array ℕ := #[0x50000a00008000a000140020000400004000c0001800018004800090000c0001000240004800030003c000300060000c0000c00090000c001200018000300040000800008000c000180001000180002000200004000080005000040004000040003000040002000040001,0x6c00030001c005a000780005000a800060003400c000180003000040012000240002400024006c0009000060006c0009001000020000200060000600008000640005000a0001400014003c000780006000d800120002400900012000180000c001e0003c0005000540003,0x1e00028000200050000a0000a002d0003c000500004000700007000b4000f005a00078000f0000c003c0007800060018000300003000030009600078000a000fc00150001c007800078000300038000700150002a0005401b000240003000018001a0003400d8001b00036,0xc004800090000c00010000080011800230001c00380002000230001400160050000a0000a005a000b4000f0000c000080008803c00078000f00014000100020000400004000510006c024000240001800b400168002d0005a000b400090009c000d0028000500005001e0,0xa000050002c007000040012c000f0078000f0000f0000f0000a002a00054000540144001b00d8001b0003600048000600004000a2000d8087000b4000b4000900360006c000d8001200008000c8000a001f8002a0001c002c00058021c002d0001e000f406c0009000120,0x2000210002c004402d0002d00024000100054000a8000a8030000600006000020004200058000b001600008000440118000a004b0003c0002800a000140001400008000d0000d001a40015001540900012000120001200012003800070000e0001c0040000800004000c8,0x1a0003400068006a03c00078000780006000080028800360003600024004e0003400370002c0084001080021010e0016800120000c000cc0011002200044000880011002c00058000b0000b001900032000640258001e0168002d0005a00078000a0000400041000340068,0x540005400030004c0180003000030000100031800420002c0017005e8007e0005401f8003f0007e000fc00090004c0138001a0000d00348002a0003800fc00150001c00038001d0058000b00004001080016000160016c000d00270004e0006801900032000640005000d0,0x38003a00074003b00d0001a0001a0001a008400108001080960012c00258004b000640006401980033000440004400cc0019800330144001b0001b0000c0012c001900264120002400024000180000c0019800220068000d00004000630008403f00054000700007002a0,0x260004c009a087000b4000f0000c006c000d800120001800020000200070000e0000e007e000fc001f8002a00038]
  let f : ℕ → ℕ := fun i => (values[i/48]! >>> (18*(i%48))) % (2^18)
  let factors : Array ℕ := #[0x100052000200000000000000000000000000000000000000000000000000000000000000000100051000200000000000000000000000000000000000000000000050002000000000000000000000000000000000000000000000000000000000000000001000340002000000000000000000000000000000000000000000000000000000000000000002000330002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200032000200000000000000000000000000000000000000000000000000000000000000000100051000300000000000000000000000000000000000000001000330002000000000000000000000000000000000000000000000000000000000000000000000020003000000000000000000000000000000000000000020003100020000000000000000000000000000000000000000000000000000000000000000000000400020000000000000000000000000000000000000000000000000000000000000000010003200020000000000000000000000000000000000000000000000000000000000000000010003100020000000000000000000000000000000000000000000003000200000000000000000000000000000000000000000000000000000000000000000000001000500000000000000000000000000000000000000000000020002000000000000000000000000000000000000000000000100030000000000000000000000000000000000000000000001000200000000000000000000000000000000000000000000000000,0x1000700000000001000520003100020000000000000000000000000000000000000000000000000000000000001000710003100020000000000000000000000000000000000000000000001000d000000000000000100036000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020003500020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000320002000000000000000000000000000000000000000000000000000000000000000000000030003000000000000000000000000000000000000000000000600020000000000000000000000000000000000000000000000000000000000000000010003500020000000000000000000000000000000000000000000000000000000000000000000000200050000000000000000000000000000000000000000100053000200000000000000000000000000000000000000000000000000000000000010005100032000200000000000000000000000000000000000000000000000000000000000000000300031000200000000000000000000000000000000000000000000000000000000000000000200034000200000000000000000000000000000000000000000000000000000000000000000000000000000000000001000510003100020000000000000000000000000000000000000000000000000000000000000000010007100030000000000000000000000000,0x10005400020000000000000000000000000000000000000000000000000000000000001000520003200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000720002000000000000000000000000000000000000000010005200030000000000000000000000000000000000010005200033000200000000000000000000000000000000000000000000000000000000000000000000000000000000000001000510003400020000000000000000000000000000000000000000000000000000000000000000010003700020000000000000000000000000000000000000000000000000000000000000000000000000000000000000200051000310002000000000000000000000000000000000000000000000000000000000000000001000720003000000000000000000000000000000000000000000000000000000000000100051000330002000000000000000000000000000000000000000000000000000000000000000001000710002000000000000000000000000000000000001000710003200020000000000000000000000000000000000000000000000000000000000000000030003400020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000d100020000000000000000000000000000000000000000300033000200000000000000000000000000000000000000000000000000,0x2000370002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000710005100020000000000000000000000000000000000000000000000000000000000000000010007300020000000000000000000000000000000000000000100071000500000000000000000000000000000000000000001000b1000200000000000000010005600020000000000000000000000000000000000000000000000000000000000001000520003500020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100111000200000000001000510003600020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000200000000000000000000000000000000000000000000000000000000000000000000004000300000000000000000000000000000000000000002000360002000000000000000000000000000000000000000000000000000000000000100052000340002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000d1000300000000000000000000000000000000000000001000550002000000000000000000000000000000000000000000000000000000000000100051000350002,0x1000b0000000000000001000740002000000000000000000000000000000000002000510003200020000000000000000000000000000000000010005100037000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100071000330002000000000000000000000000000000000000000000000000000000000000000004000320002000000000000000000000000000000000000000030003700020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040003100020000000000000000000000000000000000010005300034000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030003500020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200051000200000000000000000000000000000000000100072000310002000000000000000000000000000000000000000000000000000000000000000001000b200020000000000000000000000000000000000010005300032000200000000000000000000000000000000000000000000000000000000000000000000001003d000000000000000300036000200000000000000000000000000000000000000000000000000,0x1000b10003000000000000000000000000000000000000000010011200020000000000100052000360002000000000000000000000000000000000000000000000000000000000000000000000000000000000000010007100034000200000000000000000000000000000000000000000000000000000000000000000100038000200000000000000000000000000000000000000000000000000000000000000000000000000000000000001000b1000310002000000000000000000000000000000000000000000000000000000000000000001000b30002000000000000000000000000000000000000000000000100110000000000100071000530002000000000000000000000000000000000002000510003400020000000000000000000000000000000000000000000000000000000000000000010005700020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000d2000200000000000000000000000000000000000100071000510003000000000000000000000000000000000000000010011100050000000000000002000380002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010007500020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080002000000000000000000000000000000000000000000000000000000000000000002000530002,0x100351000200000000001000510003800020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400033000200000000000000000000000000000000000000000000000000000000000000000000000000000000000001000d100031000200000000000000000000000000000000000000001000b10005000000000000000000000000000000000001000b10003200020000000000000000000000000000000000000000000000000000000000001000530003300020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001110003000000000000000000000000000000000000000010011300020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000b40002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200052000200000000000000000000000000000000000000000000000000000000000020005100033000200000000000000000000000000000000000100052000370002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000d1000500000000000000000000000000000000000000001000d30002,0x1001320002000000000000000100039000200000000000000000000000000000000000000000000000000000000000000000000000000000000000001000b200031000200000000000000000000000000000000000000000000000000000000000000000000001001700000000001000730003100020000000000000000000000000000000000000000000000000000000000001000720003300020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001300000000001000d1000330002000000000000000000000000000000000000000000000000000000010007100051000310002000000000000000000000000000000000000000000000000000000000000100072000320002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001001d0000000000000001000b500020000000000000000000000000000000000000000000000000000000000001000b1000330002000000000000000000000000000000000000000000000000000000000000000001000d10007000000000000000000000000000000000001000d10003200020000000000000000000000000000000000000000000000000000000000000000020005400020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000d40002,0x1001d100020000000000000000000000000000000000000000000001003b0000000000000001000d6000200000000000000000000000000000000000000000000000000000000000000000000000000000000000001000b1000340002000000000000000000000000000000000000000000000000000000000000200051000350002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100111000330002000000000000000000000000000000000000000000000000000000000000000000000000000000000000010011100032000200000000000000000000000000000000000000000000000000000000000000000400034000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020005100030000000000000000000000000000000000000000100112000300000000000000020003900020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010011100031000200000000000000000000000000000000000000001000d50002000000000000000000000000000000000000000000000000000000000000000001000b20003000000000000000000000000000000000001000720003400020000000000000000000000000000000000000000000000000000000000000000000000000000000000000100071000350002,0x1000b1000710002000000000010005300036000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030003800020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010007600020000000000000000000000000000000000000000000000000000000000001000720003500020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
  let fac : ℕ → List (ℕ × ℕ) := fun i =>
    let word := (factors[i/48]! >>> (100*(i%48))) % (2^100)
    ((List.range 5).filterMap (fun t =>
        let u := (word >>> (20*t)) % 1048576
        if u=0 then none else some (u%65536,u/65536)))
  let directory : Array (Array ℕ) := #[#[0x0,0xf008006004002001,0x2e01200d00a003,0x6f05f03603101f01d01a018015005,0x8702902200b007,0xef0b405b04304003302c009,0x6605904d03d02601601000e,0xca0b808507206d05e,0x12011210d1030cf0bb0b60ab08e04804501300c,0x16d14409705004b03a019,0xe50cd08b07502f02d,0x17614012f11e10f0ee,0x19518d17e13907f07802301b011,0x169159142122101095064058,0x1b016616206e,0x8303401e],#[0x18817915e1241190f20ec0da0a50a205402a014,0x19c13713310c,0xf903b020017,0x1c416c,0x152092088041030,0x1720ff0e207306a032,0x15b1100c80b3,0x175,0x9d07c04603702701c,0x1a019312c044,0x1a915614e065,0xa006004c,0x1821630f5086,0x1ae161,0xc507607005c03e035,0x0],#[0x1b914804902b,0x18613d11f,0x18b1340aa,0xb90b5,0xd405104e024021,0x0,0x1c5,0x96,0x10a1070f00b008f08c042,0x0,0x1671160cb06b05a,0x0,0x1300c9,0x98084,0x0,0x0],#[0xc00ac079067055028,0x0,0x12d0ce,0x199138,0x14f102,0x0,0x1450d806103c,0x141,0x1b61b113c0f60b7,0x0,0x1af,0x1ad,0xea0e608908003f,0xc4,0x0,0x16e074],#[0xbc0a304a,0x123,0x1a617713e111,0x0,0x19d13511d,0x0,0xba,0x0,0x13a0fa0d0038025,0x0,0x0,0x194,0x17d,0x0,0x157143,0x0],#[0x1040a609308d,0xa1,0x0,0x0,0x17f1640e306c,0xfe,0x0,0x0,0x15c13110e,0x0,0x9905d,0x15a,0x0,0x0,0x0,0x0],#[0x18e1491130db056047,0x0,0x0,0x187,0x1a115312e,0x0,0x19a18c,0x0,0x1aa16a150121,0x100,0x14d,0x0,0x1960e006204f,0x0,0x0,0x0],#[0x1830f70ed0d7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x12a09008107d071,0x0,0x0,0x0,0x0,0x0,0x17316f0cc,0x0],#[0x1bc1ba0fc0f30bf0a4,0x0,0x0,0x0,0x13f,0x0,0x0,0x0,0x136,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x11a09e068052039,0x0,0x0,0x0,0x0,0x0,0x77,0x0,0x0,0x192,0x1c3,0x0,0x158,0x0,0x0,0x0],#[0x1250b1094,0x0,0xd9,0x0,0x0,0x0,0x0,0x0,0x1b21170e4,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1a415f132109,0x0,0x0,0x0,0xd50c609a08a,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1bf17a0bd07a057,0x0,0x0,0x0,0x0,0x0,0x178,0x0,0x1540f1,0x0,0x0,0x0,0x19e19b,0x0,0x0,0x0],#[0x189151,0x0,0x168,0x0,0x0,0x0,0x0,0x0,0x1460d1063,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1b70f8,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1080e70ad0a707e,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x170165,0x0,0x0,0x0],#[0x1900fd0f4,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a715d,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x198,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10b,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0xfb0dc0c1053,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a20eb,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x16b,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1050b2,0x0,0x0,0x0,0xe1,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x184180118,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1a5160,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x13b09b082,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x174,0x0,0x0,0x0,0x0,0x0],#[0x1bd1bb1140df07b,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x155,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x19f,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1ab18a1270af,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1970d2069,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1c21b8,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x14a1260a8091,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1b3171,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x19117c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1a8,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc7,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x18f0c20be09f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1a312b,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x129106,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x147,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x181,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0xde0c3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x11b0d60ae09c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1be17b14c115,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1c11ac12811c,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0xdd0d3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x14b0e9,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1c00e80a9,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1b5,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x1b4185,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]]
  let bucket : ℕ → Finset ℕ := fun x =>
    let word := (directory[(x%1024)/16]!)[x%16]!
    ((List.range (if word=0 then 0 else word.log2/12+1)).map
      (fun t => (word >>> (12*t))%4096-1)).toFinset
  let ok : ℕ → Bool := fun i =>
    decide (i ∈ bucket (f i)) && (decide (452 ≤ i) ||
      (let c := ((bucket (f i)).filter (fun j => j ≤ i ∧ f j=f i)).card
       if 1<c then decide (f (i+1)=c*f i) else
         let s := (fac i).foldr (fun (z : ℕ × ℕ) (s : ℕ × ℕ × Bool) =>
           (z.1^z.2*s.1,(z.2+1)*s.2.1,decide (z.1.Prime ∧ z.1.Coprime s.1) && s.2.2)) (1,1,true)
         s.2.2 && decide (s.1=f i ∧ f (i+1)=f i/s.2.1)))
  have checks : ∀ i<453, ok i=true := by
    apply blocks_true ok 453 64 8 (by decide) (by decide)
    intro q
    fin_cases q <;> decide +kernel
  have exactValues : ∀ i<453, a (i+1)=f i := by
    apply indexed_prefix 453 f bucket fac (by decide +kernel)
    · intro i hi
      have h := checks i hi
      simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1
    · intro i hi
      have hb := checks i (by omega)
      simp only [ok,Bool.and_eq_true] at hb
      have h := hb.2
      simpa only [show ¬ 452 ≤ i by omega,decide_false,Bool.false_or] using h
  let times : List ℕ := [0,2,4,6,8,13,93,11,24,44,237,16,87,109,29,19,267,22,363,47,49,178,27,67,100,75,133,52,42,286,169,180,32,452,149,65,89,200,131,39,205,257,59,182,62,115,73,272,185,36,322,140,107,92,70,78,112,203,56,227,137]
  have allTimes : times.all (fun i => decide (i<453))=true := by decide +kernel
  have hits : times.map f=[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35,36,38,39,40,42,44,45,48,50,52,54,56,60,63,64,66,70,72,78,80,84,90,96,108,120,126,144,168,180] := by decide +kernel
  intro y hy
  rw [←hits] at hy
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hy
  exact ⟨i,exactValues i (of_decide_eq_true (List.all_eq_true.mp allTimes i mem))⟩

theorem quotient_interval_1 (x : ℕ) (lb : 1≤x) (ub : x<129) (h : x/x.divisors.card≤10) :
    ∃ i : ℕ, a (i+1)=x := by
  let packed : ℕ := 0x70002000000000000000000001007f000000000010007200031000200000000000000000000300050000000000000001001f2000200000000000000010029100030000000000000001003d10002000000000000000000002000b000000000010005100033000200000000000000010011100070000000000000001003b100020000000000000001000d200030000000000000001001d200020000000000000001001710005000000000010013100031000200000000000000000000100710000000000000001000740002000000000000000100251000300000000001000b1000510002000000000000000000001006d0000000000000003000320002000000000000000000001006b000000000000000100351000200000000001000710005100030000000000000001000d3000200000000000000000000100670000000000100111000310002000000000000000000001006500000000000000020005200020000000000000001000b2000300000000000000020007100020000000000000000000010061000000000000000100035000200000000000000010013100050000000000000001002f100020000000000000001001f1000300000000000000010017200020000000000000001000d10007000000000010005200031000200000000000000000000100590000000000000001000b300020000000000000001001d100030000000000000001002b10002000000000000000100111000500000000001000710003200020000000000000000000010053000000000000000100291000200000000000000000000400030000000000000001000540002000000000000000000001004f00000000001000d10003100020000000000000001000b10007000000000000000100132000200000000000000020005100030000000000000001002510002000000000000000000001004900000000000000020003300020000000000000000000010047000000000010007100051000200000000000000010017100030000000000000001001120002000000000000000000001004300000000001000b10003100020000000000000001000d10005000000000000000000006000200000000000000010007200030000000000000001001f10002000000000000000000001003d0000000000100051000320002000000000000000000001003b0000000000000001001d10002000000000000000100131000300000000000000010007300020000000000000001000b10005000000000000000300031000200000000000000000000100350000000000000001000d200020000000000000001001110003000000000000000200051000200000000000000000000200070000000000000001000340002000000000000000000001002f000000000000000100171000200000000000000010005200030000000000000001000b20002000000000000000000001002b0000000000100071000310002000000000000000000001002900000000000000010005300020000000000000001000d10003000000000000000100131000200000000000000000000100250000000000000002000320002000000000000000100071000500000000000000010011100020000000000000001000b100030000000000000000000050002000000000000000000001001f0000000000100051000310002000000000000000000001001d000000000000000100072000200000000000000000000300030000000000000001000d100020000000000000000000020005000000000000000100033000200000000000000000000100170000000000000001000b1000200000000000000010007100030000000000000001000520002000000000000000000001001300000000000000020003100020000000000000000000010011000000000000000000004000200000000000000010005100030000000000000001000710002000000000000000000001000d0000000000000001000320002000000000000000000001000b0000000000000001000510002000000000000000000002000300000000000000000000300020000000000000000000010007000000000000000100031000200000000000000000000100050000000000000000000020002000000000000000000001000300000000000000000000100020000000000000000000000000
  let rows := (List.range 128).map (fun i =>
    let word := (packed >>> (100*i)) % (2^100)
    ((List.range 5).filterMap (fun t =>
        let u := (word >>> (20*t)) % 1048576
        if u=0 then none else some (u%65536,u/65536))))
  have hrow := quotient_table rows 1 10 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35,36,38,39,40,42,44,45,48,50,52,54,56,60,63,64,66,70,72,78,80,84,90,96,108,120,126] (by decide +kernel) x lb
      (by simpa [rows] using ub) h
  exact prefix_candidates x ((by decide +kernel : ∀ v ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35,36,38,39,40,42,44,45,48,50,52,54,56,60,63,64,66,70,72,78,80,84,90,96,108,120,126] : List ℕ), v ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35,36,38,39,40,42,44,45,48,50,52,54,56,60,63,64,66,70,72,78,80,84,90,96,108,120,126,144,168,180] : List ℕ)) x hrow)

theorem quotient_interval_129 (x : ℕ) (lb : 129≤x) (ub : x<257) (h : x/x.divisors.card≤10) :
    ∃ i : ℕ, a (i+1)=x := by
  let packed : ℕ := 0x8000200000000001001110005100030000000000000001007f10002000000000000000100171000b000000000010007200032000200000000000000000000100fb000000000000000300051000200000000000000010053100030000000000000001001f30002000000000000000100131000d000000000010029100031000200000000000000020007100050000000000000001003d2000200000000000000000000500030000000000000002000b1000200000000000000000000100f1000000000010005100034000200000000000000000000100ef00000000001001110007100020000000000000001004f100030000000000000001003b200020000000000000001002f1000500000000001000d200031000200000000000000000000100e90000000000000001001d3000200000000001000b1000710003000000000010017100051000200000000000000000000100e5000000000010013100032000200000000000000000000100e300000000000000010071100020000000000000002000520003000000000000000100075000200000000000000000000100df0000000000100251000310002000000000000000100111000d00000000001000b100052000200000000000000010049100030000000000000001006d100020000000000000001001f1000700000000000000030003300020000000000000001002b100050000000000000001006b100020000000000000001004710003000000000000000100352000200000000000000000000100d30000010007100051000310002000000000000000100131000b0000000000000001000d4000200000000000000010017200030000000000000001006710002000000000000000100291000500000000001001110003200020000000000000001001d1000700000000000000010065100020000000000000001004310003000000000000000200053000200000000000000000000100c700000000001000b200031000200000000000000000000100c5000000000000000200072000200000000001000d1000510003000000000000000100611000200000000000000000000100c1000000000000000100036000200000000000000000000100bf000000000010013100051000200000000000000010007300030000000000000001002f20002000000000000000100111000b00000000001001f1000310002000000000000000100251000500000000000000010017300020000000000000001003d1000300000000001000d100071000200000000000000000000100b5000000000010005200032000200000000000000000000100b300000000000000010059100020000000000000001003b100030000000000000001000b40002000000000000000100072000500000000001001d100031000200000000000000000000100ad0000000000000001002b2000200000000000000010013200030000000000100111000510002000000000000000000002000d000000000010007100033000200000000000000000000100a7000000000000000100531000200000000001000b1000510003000000000000000100292000200000000000000000000100a300000000000000040003100020000000000000001001710007000000000000000100055000200000000000000010035100030000000000000001004f10002000000000000000000001009d00000000001000d10003200020000000000000001001f1000500000000001000b1000710002000000000000000100112000300000000000000010013300020000000000000000000010097000000000020005100031000200000000000000000000100950000000000000001002520002000000000000000200071000300000000000000010049100020000000000000001001d1000500000000000000020003400020000000000000001000d1000b00000000000000010047100020000000000000001002f100030000000000100071000520002000000000000000000001008b00000000001001710003100020000000000000000000010089000000000000000100113000200000000000000010005300030000000000000001004310002000000000000000100131000700000000001000b1000320002000000000000000000001008300000000001000d10005100020000000000000001002b10003
  let rows := (List.range 128).map (fun i =>
    let word := (packed >>> (100*i)) % (2^100)
    ((List.range 5).filterMap (fun t =>
        let u := (word >>> (20*t)) % 1048576
        if u=0 then none else some (u%65536,u/65536))))
  have hrow := quotient_table rows 129 10 [144,168,180] (by decide +kernel) x lb
      (by simpa [rows] using ub) h
  exact prefix_candidates x ((by decide +kernel : ∀ v ∈ ([144,168,180] : List ℕ), v ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35,36,38,39,40,42,44,45,48,50,52,54,56,60,63,64,66,70,72,78,80,84,90,96,108,120,126,144,168,180] : List ℕ)) x hrow)

theorem quotient_interval_257 (x : ℕ) (lb : 257≤x) (ub : x<385) (h : x/x.divisors.card≤10) :
    ∃ i : ℕ, a (i+1)=x := by
  let packed : ℕ := 0x1000370002000000000000000000001017f000000000000000100bf100020000000000000001007f100030000000000100131000520002000000000000000000001017b00000000001000730003100020000000000000001001d1000d0000000000000001002f3000200000000000000030005100030000000000100111000b10002000000000000000000001017500000000001001f10003200020000000000000001003510007000000000010025100051000200000000000000010029200030000000000000001001740002000000000000000000001016f00000000001003d1000310002000000000000000100491000500000000001000d10007200020000000000000002000b10003000000000000000100b510002000000000000000000002001300000000001000520003300020000000000000000000010167000000000000000100b31000200000000001001110007100030000000000000001005920002000000000000000100471000500000000001003b100031000200000000000000000000101610000000000000001000b500020000000000000001000d300030000000000100072000510002000000000000000000001015d00000000001001d1000320002000000000000000000001015b000000000000000100ad1000200000000001001710005100030000000000000001002b30002000000000000000000003000700000000001001320003100020000000000000001001f1000b000000000010011100052000200000000000000010071100030000000000000002000d10002000000000000000000001015100000000001000710003400020000000000000001004310005000000000000000100a71000200000000000000010025200030000000000000001005320002000000000000000000001014b000001000b1000510003100020000000000000001002f1000700000000000000010029300020000000000000001006d10003000000000000000100a3100020000000000000001000d200050000000000000004000320002000000000000000100131001100000000001001710007100020000000000000001006b1000300000000000000010005600020000000000000001001d1000b0000000000100351000310002000000000000000000001013d0000000000000001004f2000200000000001000710005200030000000000000001009d10002000000000000000000001013900000000001000d1000330002000000000000000000001013700000000001001f1000510002000000000000000100671000300000000001000b1000720002000000000000000000001013300000000001001120003100020000000000000001003d100050000000000000001001340002000000000000000100651000300000000000000010097100020000000000000001002b100070000000000200051000320002000000000000000100171000d00000000000000010095100020000000000000001000b3000300000000000000010025300020000000000000001003b10005000000000020007100031000200000000000000000000101250000000000000001004920002000000000000000100611000300000000001001d100051000200000000000000000000200110000000000000002000350002000000000000000100291000700000000001000d1000b1000200000000001001310005100030000000000000001004720002000000000000000000001011b00000000001002f1000310002000000000000000000001011900000000001000710005300020000000000000001001f200030000000000000001008b10002000000000000000000001011500000000001001710003200020000000000000001000b20005000000000000000100891000200000000001000d10007100030000000000000001001140002000000000000000000001010f0000000000100053000310002000000000000000000001010d000000000000000100432000200000000000000010059100030000000000100131000710002000000000000000100351000500000000001000b1000330002000000000000000000001010700000000000000010083100020000000000000001001d2000300000000001000d1000520002000000000000000100251000700000000001002b10003100020000000000000000000010101
  let rows := (List.range 128).map (fun i =>
    let word := (packed >>> (100*i)) % (2^100)
    ((List.range 5).filterMap (fun t =>
        let u := (word >>> (20*t)) % 1048576
        if u=0 then none else some (u%65536,u/65536))))
  have hrow := quotient_table rows 257 10 [] (by decide +kernel) x lb
      (by simpa [rows] using ub) h
  simp at hrow

theorem quotient_interval_385 (x : ℕ) (lb : 385≤x) (ub : x<484) (h : x/x.divisors.card≤10) :
    ∃ i : ℕ, a (i+1)=x := by
  let packed : ℕ := 0x100171000710003000000000000000100f110002000000000000000100251000d000000000010005100035000200000000000000000000101df000000000000000100ef1000200000000000000010035200030000000000100111000720002000000000000000100132000500000000001004f10003100020000000000000001002b1000b0000000000000001003b300020000000000000001009d1000300000000001002f1000510002000000000000000100431000700000000001000d200032000200000000000000000000101d3000000000000000100e91000200000000001001f10005100030000000000000001001d4000200000000000000000000101cf000001000b10007100031000200000000000000000000101cd00000000001001710005200020000000000000001001130003000000000000000100e51000200000000000000000000101c9000000000010013100033000200000000001000d1000710005000000000000000100e31000200000000000000010097100030000000000000001007120002000000000000000100291000b000000000020005200031000200000000000000000000101c100000000000000010007600020000000000000001009510003000000000000000100df100020000000000000001005910005000000000010025100032000200000000000000000000101bb0000000000100111000d10002000000000000000200072000300000000001000b100053000200000000000000000000101b7000000000010049100031000200000000000000010017100130000000000000001006d2000200000000001001d100051000300000000001001f100071000200000000000000000000101b1000000000000000300034000200000000000000000000101af00000000001002b100051000200000000001000d1000b100030000000000000001006b200020000000000000001003d100070000000000100471000310002000000000000000100112000500000000000000010035300020000000000000001002f20003000000000000000100d31000200000000000000000000101a5000001000710005100032000200000000000000000000101a30000000000100131000b100020000000000000001008b100030000000000000001000d50002000000000000000100531000500000000001001720003100020000000000000001003b1000700000000000000010067200020000000000000001008910003000000000010029100051000200000000000000000000101990000000000100111000330002000000000000000100251000b00000000001001d1000710002000000000000000100054000300000000000000010065200020000000000000001001f1000d0000000000100431000310002000000000000000000001019100000000000000020005400020000000000100131000710003000000000000000100c710002000000000000000000001018d00000000001000b20003200020000000000000001004f10005000000000000000100c510002000000000000000100831000300000000000000020007300020000000000000001001710011000001000d100051000310002000000000000000000001018500000000000000010061200020000000000000001002b20003000000000000000100c11000200000000001000b1000710005
  let rows := (List.range 99).map (fun i =>
    let word := (packed >>> (100*i)) % (2^100)
    ((List.range 5).filterMap (fun t =>
        let u := (word >>> (20*t)) % 1048576
        if u=0 then none else some (u%65536,u/65536))))
  have hrow := quotient_table rows 385 10 [] (by decide +kernel) x lb
      (by simpa [rows] using ub) h
  simp at hrow

/-- The finite quotient table and the orbit certificate cover all positive inputs
with divisor quotient at most 10. -/
theorem cover_small_quotients (x : ℕ) (xp : 0<x) (h : x/x.divisors.card≤10) :
    ∃ i : ℕ, a (i+1)=x := by
  have size := preimage_bound (x/x.divisors.card) x xp rfl
  have small : x < 484 := by nlinarith only [size,Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2]
  by_cases h129 : x<129
  · exact quotient_interval_1 x (by omega) h129 h
  by_cases h257 : x<257
  · exact quotient_interval_129 x (by omega) h257 h
  by_cases h385 : x<385
  · exact quotient_interval_257 x (by omega) h385 h
  exact quotient_interval_385 x (by omega) small h

end Sycamore

namespace Sycamore
open OMA.S_oeis_a353960

/-- The conjectured formula holds for all targets from 2 through 10.
The counts refer to occurrences throughout the infinite orbit. -/
theorem count_through_10 (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 10) :
    C m=A125057 m+(m.divisors.filter (fun d => 1<d ∧ d≤C (m/d))).card :=
  (all_preimages_iff m lo).mpr (fun x xp eq => cover_small_quotients x xp (eq ▸ hi))

end Sycamore

namespace OMA.R_oeis_a353960_R2
open OMA.S_oeis_a353960

/-- For each remaining prime, at least one input mapping to that prime is visited. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 10<p/p.divisors.card →
  ∃ x : ℕ, (0<x ∧ x/x.divisors.card=p) ∧ ∃ i : ℕ, a (i+1)=x

/-- Visit the remaining composites that cannot be reached via multiplication
on a repeated visit to any proper divisor. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → ¬ m.Prime → 10 < m/m.divisors.card →
  (∀ d : ℕ, d ∣ m → 1<d → C (m/d)<d) → ∃ i : ℕ, a (i+1)=m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353960.main := by
  intro primes composites
  apply Sycamore.conjecture_iff_coverage.mpr
  intro m pos
  by_cases small : m/m.divisors.card ≤ 10
  · exact Sycamore.cover_small_quotients m pos small
  have low : 10 < m/m.divisors.card := by omega
  have big := Nat.div_le_self m m.divisors.card
  by_cases pr : m.Prime
  · exact (Sycamore.prime_visit_iff m pr (by omega)).mpr (primes m pr low)
  by_cases other : ∃ d : ℕ, d ∣ m ∧ 1<d ∧ d≤C (m/d)
  · obtain ⟨d,divides,large,freq⟩ := other
    exact Sycamore.visit_from_repeat m d pos divides large freq
  apply composites m (by omega) pr low
  intro d divides large
  exact lt_of_not_ge (fun freq => other ⟨d,divides,large,freq⟩)

end OMA.R_oeis_a353960_R2
