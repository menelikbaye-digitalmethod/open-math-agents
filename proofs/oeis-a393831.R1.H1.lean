import OMAReductions.R_oeis_a393831_R1

-- Credit: @manolosake

section


section

open Filter Finset
open scoped Topology

namespace SeatingTruncation

/-- The probability-space truncation will be applied once to edges and once to vertices. -/
theorem bonferroni (b L : ℕ) :
    |(if b = 0 then 1 else 0 : ℤ) -
      ∑ k ∈ range (L+1), (-1:ℤ)^k * (b.choose k : ℤ)| ≤ b.choose (L+1) := by
  cases b with
  | zero => simp [Finset.sum_range_succ']
  | succ b =>
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp only [Nat.succ_ne_zero, if_false, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, Nat.abs_cast]
    exact_mod_cast (show b.choose L ≤ (b+1).choose (L+1) by rw [Nat.choose_succ_succ]; omega)

noncomputable def cutoff := Nat.nthRoot 8

theorem cutoff_atTop : Tendsto cutoff atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k^8)] with n h
  exact (Nat.le_nthRoot_iff (by decide : 8 ≠ 0)).mpr h

private theorem geometric_majorant (d l : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    ((l:ℝ)+1)^d * A^l ≤ ((2:ℝ)^d * A)^l := by
  have le : (l:ℝ)+1 ≤ (2:ℝ)^l := by exact_mod_cast l.lt_two_pow_self
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  gcongr

/-- A factorial truncation beyond the eighth root decays faster than every inverse power,
including polynomial moment weights. -/
theorem negligible (J d : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    Tendsto (fun n : ℕ => (n:ℝ)^J * ((cutoff n:ℝ)+1)^d * A^(cutoff n) /
      (cutoff n).factorial) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by positivity) _ ((FloorSemiring.tendsto_pow_div_factorial_atTop
    ((2:ℝ)^(8*J+d)*A)).comp cutoff_atTop)
  intro n
  change _ ≤ ((2:ℝ)^(8*J+d)*A)^(cutoff n) / (cutoff n).factorial
  have bound : (n:ℝ) ≤ ((cutoff n:ℝ)+1)^8 := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 8 ≠ 0) n).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (((cutoff n:ℝ)+1)^8)^J * ((cutoff n:ℝ)+1)^d * A^(cutoff n) := by gcongr
    _ = ((cutoff n:ℝ)+1)^(8*J+d)*A^(cutoff n) := by rw [pow_add, pow_mul]
    _ ≤ _ := geometric_majorant _ _ _ ha

private theorem shift_weight (A : ℝ) (ha : 0 ≤ A) (L r : ℕ) :
    A^(L+r)/(L+r).factorial ≤ (A^L/L.factorial)*(A^r/r.factorial) := by
  rw [← mul_div_mul_comm, pow_add]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add L r)

theorem tail (d L : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    (∑' r : ℕ, (((L+r:ℕ):ℝ)+1)^d * A^(L+r)/(L+r).factorial) ≤
      (((2:ℝ)^d*A)^L/L.factorial) * ∑' r : ℕ, ((2:ℝ)^d*A)^r/r.factorial := by
  let C := (2:ℝ)^d*A
  let f := fun r : ℕ => (((L+r:ℕ):ℝ)+1)^d * A^(L+r)/(L+r).factorial
  let g := fun r : ℕ => (C^L/L.factorial)*(C^r/r.factorial)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have upper : ∀ r, f r ≤ g r := fun r =>
    (div_le_div_of_nonneg_right (geometric_majorant _ _ _ ha) (by positivity)).trans
      (shift_weight C hC L r)
  have sg : Summable g := (Real.summable_pow_div_factorial C).mul_left _
  have sf : Summable f := sg.of_nonneg_of_le (fun r => by dsimp [f]; positivity) upper
  simpa [f,g,tsum_mul_left] using sf.tsum_le_tsum upper sg

theorem negligible_tail (J d : ℕ) (A : ℝ) (ha : 0 ≤ A) :
    Tendsto (fun n : ℕ => (n:ℝ)^J * ∑' r : ℕ,
      (((cutoff n+r:ℕ):ℝ)+1)^d * A^(cutoff n+r)/(cutoff n+r).factorial) atTop (𝓝 0) := by
  let C := (2:ℝ)^d*A
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have lim := (negligible J 0 hC).mul_const (∑' r : ℕ, C^r/r.factorial)
  simp only [pow_zero,mul_one,zero_mul] at lim
  apply squeeze_zero (fun n => by exact mul_nonneg (by positivity) (tsum_nonneg (fun r => by positivity))) _ lim
  intro n
  calc
    _ ≤ (n:ℝ)^J * ((C^(cutoff n)/(cutoff n).factorial) * ∑' r : ℕ, C^r/r.factorial) :=
      mul_le_mul_of_nonneg_left (tail d (cutoff n) A ha) (by positivity)
    _ = _ := by ring

end SeatingTruncation
end

section

open Finset OMA.S_oeis_a393831
namespace SeatingEdgeEvents

def next {n : ℕ} [NeZero n] (x : Fin n) : Fin n :=
  ⟨(x.val+1)%n, Nat.mod_lt _ (NeZero.pos n)⟩

private lemma next_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) : next x ≠ x := by
  intro e
  have ne := congrArg Fin.val e
  change (x.val+1)%n = x.val at ne
  by_cases h : x.val+1<n
  · rw [Nat.mod_eq_of_lt h] at ne; omega
  · have xl := x.isLt
    rw [show x.val+1=n by omega,Nat.mod_self] at ne
    omega

private lemma adjacent_symm {n : ℕ} {x y : Fin n} (h : Adjacent x y) : Adjacent y x :=
  ⟨h.1.symm,h.2.symm⟩

/-- Each original undirected edge is inspected in the positive circular direction. -/
noncomputable def bad {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) : ℕ := by
  classical exact (univ.filter fun x => Adjacent (p x) (p (next x))).card

theorem avoid_iff {n : ℕ} [NeZero n] (hn : 2≤n) (p : Equiv.Perm (Fin n)) :
    IsAdmissible p ↔ (∀ x, p x ≠ x) ∧ bad p=0 := by
  classical
  have zero : bad p=0 ↔ ∀ x, ¬Adjacent (p x) (p (next x)) := by
    simp [bad,filter_eq_empty_iff]
  rw [zero]
  constructor
  · intro h
    exact ⟨h.1,fun x => h.2 x _ ⟨(next_ne hn x).symm,Or.inl rfl⟩⟩
  · rintro ⟨hf,he⟩
    refine ⟨hf, fun x y hxy hadj => ?_⟩
    rcases hxy.2 with h|h
    · have eq : next x=y := Fin.ext h
      exact he x (eq.symm ▸ hadj)
    · have eq : next y=x := Fin.ext h
      exact he y (eq.symm ▸ adjacent_symm hadj)

noncomputable def trunc (b L : ℕ) : ℝ :=
  ∑ k ∈ range (L+1), (-1:ℝ)^k * (b.choose k : ℝ)

theorem real_bound (b L : ℕ) : |(if b=0 then 1 else 0 : ℝ)-trunc b L| ≤ b.choose (L+1) := by
  unfold trunc
  exact_mod_cast SeatingTruncation.bonferroni b L

/-- The first truncation bound holds for the exact count in the catalogue. -/
theorem approximation {n : ℕ} [NeZero n] (hn : 2≤n) (L : ℕ) :
    |(count n : ℝ)/n.factorial -
      (∑ p : Equiv.Perm (Fin n), if ∀ x, p x ≠ x then trunc (bad p) L else 0)/n.factorial| ≤
      (∑ p : Equiv.Perm (Fin n), ((bad p).choose (L+1):ℝ))/n.factorial := by
  classical
  let exactTerm (p : Equiv.Perm (Fin n)) : ℝ := if IsAdmissible p then 1 else 0
  have cnt : (count n : ℝ) = ∑ p, exactTerm p := by
    simp [count,exactTerm,Finset.sum_boole]
  rw [cnt,←sub_div,abs_div,abs_of_nonneg (show 0≤(n.factorial:ℝ) by positivity),
    ←Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases hf : ∀ x, p x ≠ x
  · simpa [exactTerm,avoid_iff hn p,hf] using real_bound (bad p) L
  · simp [exactTerm,avoid_iff hn p,hf]

end SeatingEdgeEvents
end

section

namespace SeatingFixedMoments
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def fixedIn (D : Finset α) (p : Equiv.Perm α) : Finset α := D.filter fun x => p x=x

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

private theorem selections (D : Finset α) (r : ℕ) (p : Equiv.Perm α) :
    (fixedIn D p).powersetCard r = (D.powersetCard r).filter fun t => ∀ x∈t, p x=x := by
  ext t
  simp only [mem_powersetCard,mem_filter,fixedIn]
  constructor
  · rintro ⟨sub,sz⟩
    exact ⟨⟨fun x hx => (mem_filter.mp (sub hx)).1,sz⟩,fun x hx => (mem_filter.mp (sub hx)).2⟩
  · rintro ⟨⟨sub,sz⟩,fixes⟩
    exact ⟨fun x hx => mem_filter.mpr ⟨sub hx,fixes x hx⟩,sz⟩

/-- Exact factorial moments for the number of available diagonal coincidences in a uniform
permutation of the free locations. -/
theorem count_moment (D : Finset α) (r : ℕ) :
    (∑ p : Equiv.Perm α,(fixedIn D p).card.choose r) =
      D.card.choose r * (Fintype.card α-r).factorial := by
  classical
  calc
    _ = ∑ p : Equiv.Perm α, ∑ t ∈ D.powersetCard r, if ∀ x∈t, p x=x then 1 else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [←card_powersetCard,selections]
      simp
    _ = ∑ t ∈ D.powersetCard r, (Fintype.card α-r).factorial := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      have e := fixed_on t
      rw [(mem_powersetCard.mp ht).2] at e
      simpa using e
    _ = _ := by simp [card_powersetCard]

theorem normalized_bound (D : Finset α) (r : ℕ) :
    (∑ p : Equiv.Perm α, ((fixedIn D p).card.choose r:ℝ))/(Fintype.card α).factorial ≤
      1/r.factorial := by
  classical
  have e : (∑ p : Equiv.Perm α, ((fixedIn D p).card.choose r:ℝ)) =
      (D.card.choose r : ℝ)*(Fintype.card α-r).factorial := by exact_mod_cast count_moment D r
  rw [e,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show D.card.choose r*(Fintype.card α-r).factorial*r.factorial ≤ (Fintype.card α).factorial by
    by_cases hr : r ≤ Fintype.card α
    · calc
        _ ≤ (Fintype.card α).choose r * r.factorial * (Fintype.card α-r).factorial := by
          rw [Nat.mul_right_comm]; gcongr; exact card_le_univ D
        _ = _ := Nat.choose_mul_factorial_mul_factorial hr
    · rw [Nat.choose_eq_zero_of_lt ((card_le_univ D).trans_lt (Nat.lt_of_not_ge hr))]
      simp)

end SeatingFixedMoments
end

section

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
    rw [mem_map,mem_filter]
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
    · simpa [direction,h] using h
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
end

section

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
end

section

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
end

section

namespace SeatingEdgeLimit
open Filter Finset SeatingTruncation SeatingEdgeEvents SeatingEdgeMoments OMA.S_oeis_a393831
open scoped Topology Classical

noncomputable def approximationAt (n L : ℕ) : ℝ :=
  if h : n=0 then 0 else
    haveI : NeZero n := ⟨h⟩
    (∑ p : Equiv.Perm (Fin n), if ∀ x,p x≠x then trunc (bad p) L else 0)/n.factorial

private theorem factorial_next (L : ℕ) :
    (8:ℝ)^(L+1)/(L+1).factorial ≤ 8*((8:ℝ)^L/L.factorial) := by
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  calc
    _ ≤ (8:ℝ)^L*8/L.factorial :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) (by linarith [show 0≤(L:ℝ) by positivity]))
    _ = _ := by ring

/-- Keeping at most the eighth root of n many edge events gives the same asymptotics to
every inverse power, with the exact derangement indicator retained. -/
theorem negligible_edges (J : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^J *
      |(count n:ℝ)/n.factorial - approximationAt n (cutoff n)|) atTop (𝓝 0) := by
  have limit := (negligible J 0 (A:=8) (by norm_num)).mul_const 8
  simp only [pow_zero,mul_one,zero_mul] at limit
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ limit
  filter_upwards [eventually_ge_atTop 2,cutoff_atTop.eventually_ge_atTop 8] with n hn hL
  let : NeZero n := ⟨by omega⟩
  let L := cutoff n
  have low : L^8≤n := Nat.pow_nthRoot_le (.inl (by decide : 8 ≠ 0))
  have room : 4*(L+1)≤n := by
    have small : 8≤L := hL
    have sq : 8*L≤L*L := Nat.mul_le_mul_right _ small
    have power : L^2≤L^8 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_two] at power
    omega
  have localBound := (approximation hn L).trans (moment (s:=L+1) room)
  have e : |(count n:ℝ)/n.factorial - approximationAt n L| ≤ 8*((8:ℝ)^L/L.factorial) := by
    simpa only [approximationAt,dif_neg (NeZero.ne n)] using localBound.trans (factorial_next L)
  calc
    _ ≤ (n:ℝ)^J * (8*((8:ℝ)^L/L.factorial)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by ring

end SeatingEdgeLimit
end

section

namespace SeatingDiagonalLimit
open Finset SeatingEdgeEvents SeatingFixedMoments
open scoped Classical BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On a uniform completion with D eligible fixed positions, the exact r-th term is
choose(D,r) times a factorial. Keeping the first L terms loses at most 1/(L+1)!. -/
theorem conditional_truncation (D : Finset α) (L : ℕ) :
    |((univ.filter fun p : Equiv.Perm α => (fixedIn D p).card=0).card:ℝ)/(Fintype.card α).factorial -
      (∑ k ∈ range (L+1), (-1:ℝ)^k*(D.card.choose k:ℝ)*(Fintype.card α-k).factorial) /
        (Fintype.card α).factorial| ≤ 1/(L+1).factorial := by
  classical
  let N := Fintype.card α
  have count : ((univ.filter fun p : Equiv.Perm α => (fixedIn D p).card=0).card:ℝ) =
      ∑ p : Equiv.Perm α, if (fixedIn D p).card=0 then 1 else 0 := by simp
  have sums : (∑ p : Equiv.Perm α, trunc (fixedIn D p).card L) =
      ∑ k∈range (L+1),(-1:ℝ)^k*(D.card.choose k:ℝ)*(N-k).factorial := by
    unfold trunc
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [←Finset.mul_sum]
    have h : (∑ p : Equiv.Perm α, ((fixedIn D p).card.choose k:ℝ)) =
        (D.card.choose k:ℝ)*(N-k).factorial := by exact_mod_cast count_moment D k
    rw [h,mul_assoc]
  rw [count,←sums,←sub_div,abs_div,abs_of_nonneg (by positivity : 0≤((Fintype.card α).factorial:ℝ)),
    ←sum_sub_distrib]
  refine le_trans ?_ (normalized_bound D (L+1))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => real_bound (fixedIn D p).card L)

end SeatingDiagonalLimit
end

end

section


section

namespace SeatingAffineGraph

variable {V E A : Type*}

def edgeRel (s t : E → V) (v w : V) : Prop := ∃ e, s e=v ∧ t e=w
abbrev Component (s t : E → V) := Quot (edgeRel s t)
def cls (s t : E → V) (v : V) : Component s t := Quot.mk _ v
lemma same_component (s t : E → V) (e : E) : cls s t (s e)=cls s t (t e) :=
  Quot.sound ⟨e,rfl,rfl⟩

instance finite_components [Finite V] (s t : E → V) : Finite (Component s t) :=
  Finite.of_surjective (cls s t) Quot.exists_rep

variable [AddCommGroup A]

def Solution (s t : E → V) (offset : E → A) := {f : V → A // ∀ e, f (t e)-f (s e)=offset e}

/-- For consistent equations of differences, each connected component contributes exactly one
free label, including isolated vertices. The edge family may contain parallel edges. -/
def component_values (s t : E → V) (offset : E → A) (base : Solution s t offset) :
    Solution s t offset ≃ (Component s t → A) where
  toFun x := Quot.lift (fun v => x.val v-base.val v) (by
    rintro _ _ ⟨e,rfl,rfl⟩
    have hx := x.property e
    have hb := base.property e
    abel_nf at hx hb ⊢
    grind [sub_eq_add_neg])
  invFun f := ⟨fun v => base.val v+f (cls s t v),fun e => by
    change base.val (t e)+f (cls s t (t e))-(base.val (s e)+f (cls s t (s e)))=offset e
    rw [same_component s t e]; simpa using base.property e⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    change base.val v+(x.val v-base.val v)=x.val v
    abel
  right_inv f := by
    funext z
    induction z using Quot.ind with
    | _ v => change base.val v+f (cls s t v)-base.val v=_; abel

theorem count (s t : E → V) (offset : E → A) (base : Solution s t offset) [Finite V] [Finite A] :
    Nat.card (Solution s t offset)=Nat.card A ^ Nat.card (Component s t) := by
  rw [Nat.card_congr (component_values s t offset base),Nat.card_fun]

theorem modular_count {n : ℕ} [NeZero n] [Finite V] (s t : E → V) (a : E → ℤ)
    (base : Solution s t a) :
    Nat.card (Solution s t (fun e => (a e:ZMod n)))=n^Nat.card (Component s t) := by
  have b : Solution s t (fun e => (a e:ZMod n)) := ⟨fun v => base.val v,fun e => by
    have h := congrArg (Int.castRingHom (ZMod n)) (base.property e)
    simpa only [map_sub,Int.coe_castRingHom] using h⟩
  rw [count s t _ b,Nat.card_zmod]

/-- If a system has a modular lift with residuals strictly inside one period, it already has an
integer solution. This is the consistency step in the circular hyperplane calculation. -/
theorem integer_lift {n : ℕ} (s t : E → V) (a : E → ℤ) (v : V → ℤ)
    (modular : ∀ e, (v (t e):ZMod n)-(v (s e):ZMod n)=(a e:ZMod n))
    (small : ∀ e, |v (t e)-v (s e)-a e| < (n:ℤ)) : ∀ e, v (t e)-v (s e)=a e := by
  intro e
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd _ (small e)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  exact sub_eq_zero.mpr (modular e)

end SeatingAffineGraph
end

section

namespace SeatingAffineGraph

variable {V E : Type*}

def links (s t : E → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((∃ e, s e = x ∧ t e = y) ∨ (∃ e, s e = y ∧ t e = x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma lift_edge {n : ℕ} {s t : E → V} {a : E → ℤ} {M : ℤ}
    (ha : ∀ e, |a e| ≤ M) (f : Solution s t (fun e => (a e : ZMod n))) {x y : V}
    (h : (links s t).Adj x y) :
    ∃ z : ℤ, (z : ZMod n) = f.val y - f.val x ∧ |z| ≤ M := by
  rcases h.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact ⟨a e, (f.property e).symm, ha e⟩
  · refine ⟨-a e, ?_, by simpa using ha e⟩
    simpa only [Int.cast_neg, neg_sub] using congrArg Neg.neg (f.property e).symm

lemma lift_walk {n : ℕ} {s t : E → V} {a : E → ℤ} {M : ℤ} (ha : ∀ e, |a e| ≤ M)
    (f : Solution s t (fun e => (a e : ZMod n))) {x y : V} (p : (links s t).Walk x y) :
    ∃ z : ℤ, (z : ZMod n) = f.val y - f.val x ∧ |z| ≤ (p.length : ℤ) * M := by
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons h q ih =>
    obtain ⟨u, hu, bu⟩ := lift_edge ha f h
    obtain ⟨v, hv, bv⟩ := ih
    refine ⟨u+v, by rw [Int.cast_add, hu, hv]; abel, ?_⟩
    simpa [add_mul, SimpleGraph.Walk.length_cons, add_comm] using
      (abs_add_le u v).trans (add_le_add bu bv)

/-- Once the period exceeds the largest possible residual along two simple paths and one edge,
integer and modular consistency are equivalent, including for graphs with loops and parallel edges. -/
theorem integral_iff_modular {n : ℕ} [Fintype V] (s t : E → V) (a : E → ℤ) (M : ℤ)
    (hM : 0 ≤ M) (ha : ∀ e, |a e| ≤ M)
    (hn : (2 * (Fintype.card V : ℤ) + 1) * M < (n : ℤ)) :
    Nonempty (Solution s t a) ↔ Nonempty (Solution s t (fun e => (a e : ZMod n))) := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨fun x => f.val x, fun e => ?_⟩⟩
    simpa only [map_sub, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod n)) (f.property e)
  · rintro ⟨f⟩
    let G := links s t
    let root := fun x : V => (G.connectedComponentMk x).out
    have hr (x : V) : G.connectedComponentMk (root x) = G.connectedComponentMk x :=
      Quot.out_eq _
    have lift (x : V) : ∃ z : ℤ, (z : ZMod n) = f.val x - f.val (root x) ∧
        |z| ≤ (Fintype.card V : ℤ) * M := by
      obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact (hr x)).exists_isPath
      obtain ⟨z, hz, hb⟩ := lift_walk ha f p
      exact ⟨z, hz, hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.length_lt.le) hM)⟩
    choose g hg bg using lift
    refine ⟨⟨g, integer_lift (n := n) s t a g (fun e => ?_) (fun e => ?_)⟩⟩
    · have cc : G.connectedComponentMk (s e) = G.connectedComponentMk (t e) := by
        by_cases he : s e = t e
        · rw [he]
        · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (G := G) (show G.Adj (s e) (t e) from ⟨he, Or.inl ⟨e,rfl,rfl⟩⟩)
      have roots : root (s e) = root (t e) := congrArg Quot.out cc
      calc
        _ = f.val (t e) - f.val (s e) := by rw [hg, hg, roots]; abel
        _ = _ := f.property e
    · calc
        |g (t e) - g (s e) - a e| ≤ |g (t e) - g (s e)| + |a e| := abs_sub _ _
        _ ≤ (|g (t e)| + |g (s e)|) + |a e| := by gcongr; exact abs_sub _ _
        _ ≤ ((Fintype.card V : ℤ) * M + (Fintype.card V : ℤ) * M) + M :=
          add_le_add (add_le_add (bg _) (bg _)) (ha _)
        _ = (2 * (Fintype.card V : ℤ) + 1) * M := by ring
        _ < n := hn

end SeatingAffineGraph
end

section

open Finset Polynomial

namespace SeatingAffineGraph

variable {V E : Type*} [Fintype V]

def subSrc (s : E → V) (S : Finset E) : S → V := fun i => s i.val
def subOff (a : E → ℤ) (S : Finset E) : S → ℤ := fun i => a i.val

noncomputable def characteristic (s t : E → V) (a : E → ℤ) (T : Finset E) : ℤ[X] := by
  classical
  exact ∑ S ∈ T.powerset, if Nonempty (Solution (subSrc s S) (subSrc t S) (subOff a S))
    then C ((-1 : ℤ)^S.card) * X ^ Nat.card (Component (subSrc s S) (subSrc t S)) else 0

noncomputable def avoided {n : ℕ} [NeZero n] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    Finset (V → ZMod n) := by
  classical
  exact univ.filter (fun f => ∀ e ∈ T, f (t e) - f (s e) ≠ (a e : ZMod n))

@[simp] theorem mem_avoided {n : ℕ} [NeZero n] (s t : E → V) (a : E → ℤ) (T : Finset E)
    (f : V → ZMod n) :
    f ∈ avoided s t a T ↔ ∀ e ∈ T, f (t e) - f (s e) ≠ (a e : ZMod n) := by
  classical
  simp [avoided]

/-- Exact count at each sufficiently large modulus, with a uniform explicit threshold for all
subfamilies of forbidden differences. The characteristic polynomial is independent of the modulus. -/
theorem eval_characteristic {n : ℕ} [NeZero n] (s t : E → V) (a : E → ℤ) (T : Finset E)
    (M : ℤ) (hM : 0 ≤ M) (ha : ∀ e ∈ T, |a e| ≤ M)
    (hn : (2 * (Fintype.card V : ℤ) + 1) * M < (n : ℤ)) :
    (characteristic s t a T).eval (n : ℤ) = ((avoided (n := n) s t a T).card : ℤ) := by
  classical
  let event := fun e : E => univ.filter (fun f : V → ZMod n => f (t e) - f (s e) = (a e : ZMod n))
  have av : avoided (n := n) s t a T = T.inf (fun e => (event e)ᶜ) := by
    ext f
    simp [event, Finset.mem_inf]
  rw [av, inclusion_exclusion_card_inf_compl]
  simp only [characteristic, eval_finsetSum]
  apply sum_congr rfl
  intro S hS
  let src := subSrc s S
  let dst := subSrc t S
  let off := subOff a S
  have hST := mem_powerset.mp hS
  have eqv : ↥(S.inf event) ≃ Solution src dst (fun i => (off i : ZMod n)) :=
    Equiv.subtypeEquivRight fun f => by simp [event, Finset.mem_inf, src, dst, off, subSrc, subOff]
  have cardEq : (S.inf event).card = Nat.card (Solution src dst (fun i => (off i : ZMod n))) := by
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [cardEq]
  by_cases consistent : Nonempty (Solution src dst off)
  · rw [if_pos consistent, modular_count src dst off consistent.some]
    simp [src, dst]
  · have noMod := (integral_iff_modular src dst off M hM (fun i => ha i.val (hST i.property)) hn).mpr.mt consistent
    let : IsEmpty (Solution src dst (fun i => (off i : ZMod n))) := not_nonempty_iff.mp noMod
    rw [if_neg consistent, Nat.card_of_isEmpty]
    simp

end SeatingAffineGraph
end

section

open Finset Polynomial Filter

namespace SeatingAffineGraph

variable {V E : Type*} [DecidableEq V]

def replace (x y : V) (h : x ≠ y) (v : V) : {u : V // u ≠ y} :=
  if hv : v = y then ⟨x,h⟩ else ⟨v,hv⟩

def shift (y : V) (c : ℤ) (v : V) : ℤ := if v = y then c else 0

def restricted (y : V) (c : ℤ) (s t : E → V) (a : E → ℤ) (e : E) : ℤ :=
  a e - shift y c (t e) + shift y c (s e)

def extend {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ) (f : {u : V // u ≠ y} → ZMod n)
    (v : V) : ZMod n := f (replace x y h v) + (shift y c v : ℤ)

lemma extend_base {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ)
    (f : {u : V // u ≠ y} → ZMod n) (v : {u : V // u ≠ y}) :
    extend x y h c f v.val = f v := by simp [extend, replace, shift, v.property]

lemma extend_hit {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ)
    (f : {u : V // u ≠ y} → ZMod n) :
    extend x y h c f y - extend x y h c f x = (c : ZMod n) := by
  simp [extend, replace, shift, h]

lemma extend_recover {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ) (f : V → ZMod n)
    (onEq : f y - f x = (c : ZMod n)) :
    extend x y h c (fun u => f u.val) = f := by
  funext v
  by_cases hv : v = y
  · subst v
    simp [extend, replace, shift]
    linear_combination -onEq
  · simpa using extend_base x y h c (fun u => f u.val) ⟨v,hv⟩

lemma extend_edge {n : ℕ} (x y : V) (h : x ≠ y) (c : ℤ) (s t : E → V) (a : E → ℤ)
    (f : {u : V // u ≠ y} → ZMod n) (e : E) :
    extend x y h c f (t e) - extend x y h c f (s e) = (a e : ZMod n) ↔
    f (replace x y h (t e)) - f (replace x y h (s e)) =
      (restricted y c s t a e : ZMod n) := by
  simp only [extend, restricted, Int.cast_add, Int.cast_sub]
  constructor <;> intro he <;> linear_combination he

variable [Fintype V]

noncomputable def onEdge {n : ℕ} [NeZero n] (x y : V) (c : ℤ) (s t : E → V) (a : E → ℤ)
    (T : Finset E) : Finset (V → ZMod n) := by
  classical exact (avoided s t a T).filter (fun f => f y - f x = (c : ZMod n))

omit [DecidableEq V] in
@[simp] lemma mem_onEdge {n : ℕ} [NeZero n] (x y : V) (c : ℤ) (s t : E → V) (a : E → ℤ)
    (T : Finset E) (f : V → ZMod n) :
    f ∈ onEdge x y c s t a T ↔ (∀ e ∈ T, f (t e) - f (s e) ≠ (a e : ZMod n)) ∧
      f y - f x = (c : ZMod n) := by simp [onEdge]

/-- On a hyperplane joining two distinct coordinates, deleting one coordinate and shifting
all incident integer offsets gives exactly the induced avoidance problem. -/
noncomputable def restrictionEquiv {n : ℕ} [NeZero n] (x y : V) (h : x ≠ y) (c : ℤ)
    (s t : E → V) (a : E → ℤ) (T : Finset E) :
    ↥(avoided (n := n) (replace x y h ∘ s) (replace x y h ∘ t) (restricted y c s t a) T) ≃
      ↥(onEdge (n := n) x y c s t a T) where
  toFun f := ⟨extend x y h c f.val, (mem_onEdge ..).mpr
    ⟨fun e he eq => (mem_avoided ..).mp f.property e he ((extend_edge ..).mp eq),
     extend_hit ..⟩⟩
  invFun f := ⟨fun u => f.val u.val, (mem_avoided ..).mpr (fun e he eq => by
    obtain ⟨hf, hh⟩ := (mem_onEdge ..).mp f.property
    have hit := (extend_edge x y h c s t a (fun u => f.val u.val) e).mpr eq
    rw [extend_recover x y h c f.val hh] at hit
    exact hf e he hit)⟩
  left_inv f := Subtype.ext (funext (extend_base x y h c f.val))
  right_inv f := Subtype.ext (extend_recover x y h c f.val ((mem_onEdge ..).mp f.property).2)

omit [DecidableEq V] in
theorem partition_count {n : ℕ} [NeZero n] [DecidableEq E] (s t : E → V) (a : E → ℤ) (T : Finset E)
    (i : E) :
    (avoided (n := n) s t a (insert i T)).card + (onEdge (n := n) (s i) (t i) (a i) s t a T).card =
    (avoided (n := n) s t a T).card := by
  classical
  have av : avoided (n := n) s t a (insert i T) =
      (avoided s t a T).filter (fun f => ¬ f (t i) - f (s i) = (a i : ZMod n)) := by
    ext f
    simp [and_comm]
  rw [av, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not ..

end SeatingAffineGraph
end

section

open Finset Polynomial Filter

namespace SeatingAffineGraph

variable {V E : Type*} [Fintype V]

lemma eventual_eval (s t : E → V) (a : E → ℤ) (T : Finset E) :
    ∀ᶠ n : ℕ in atTop, (characteristic s t a T).eval ((n:ℤ)+1) =
      ((avoided (n := n+1) s t a T).card : ℤ) := by
  classical
  let M : ℤ := ∑ e ∈ T, |a e|
  have hM : 0 ≤ M := Finset.sum_nonneg fun e _ => abs_nonneg _
  have bound (e : E) (he : e ∈ T) : |a e| ≤ M :=
    Finset.single_le_sum (fun i _ => abs_nonneg (a i)) he
  filter_upwards [eventually_ge_atTop ((2*(Fintype.card V:ℤ)+1)*M).toNat] with n hn
  apply eval_characteristic s t a T M hM bound
  have hm : 0 ≤ (2*(Fintype.card V:ℤ)+1)*M := by positivity
  have hn' : (((2*(Fintype.card V:ℤ)+1)*M).toNat : ℤ) ≤ n := by exact_mod_cast hn
  rw [Int.toNat_of_nonneg hm] at hn'
  simpa using (show (2*(Fintype.card V:ℤ)+1)*M < (n:ℤ)+1 by omega)

lemma polynomial_ext_eventual {p q : ℤ[X]}
    (h : ∀ᶠ n : ℕ in atTop, p.eval ((n:ℤ)+1) = q.eval ((n:ℤ)+1)) : p = q := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply p.eq_of_infinite_eval_eq q
  apply (Set.infinite_range_of_injective (f := fun k : ℕ => (k:ℤ)+N+1) (by
    intro i j eq; change (i:ℤ)+N+1=(j:ℤ)+N+1 at eq; omega)).mono
  rintro _ ⟨i,rfl⟩
  simpa using hN (i+N) (by omega)

theorem characteristic_empty (s t : E → V) (a : E → ℤ) :
    characteristic s t a ∅ = X ^ Fintype.card V := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a ∅] with n h
  rw [h]
  classical
  simp [avoided]

theorem characteristic_zero_loop [DecidableEq E] (s t : E → V) (a : E → ℤ) (T : Finset E) (i : E)
    (he : s i = t i) (h0 : a i = 0) : characteristic s t a (insert i T) = 0 := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (insert i T)] with n h
  rw [h]
  have empty : avoided (n := n+1) s t a (insert i T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    have impossible := (mem_avoided ..).mp hf i (mem_insert_self ..)
    simp [he,h0] at impossible
  simp [empty]

theorem characteristic_unequal_loop [DecidableEq E] (s t : E → V) (a : E → ℤ) (T : Finset E) (i : E)
    (he : s i = t i) (hne : a i ≠ 0) : characteristic s t a (insert i T) = characteristic s t a T := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (insert i T), eventual_eval s t a T,
    eventually_ge_atTop (a i).natAbs] with n hnew hold hn
  rw [hnew,hold]
  congr 2
  ext f
  have nz : (a i : ZMod (n+1)) ≠ 0 := by
    intro h
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
    apply hne
    apply Int.eq_zero_of_abs_lt_dvd hdvd
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_succ_of_le hn
  simp [he, nz.symm]

/-- Deletion and restriction for the actual integral polynomial, even with other parallel
or repeated constraints. The restriction has one fewer free coordinate. -/
theorem characteristic_deletion [DecidableEq E] [DecidableEq V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (i : E) (h : s i ≠ t i) :
    characteristic s t a (insert i T) = characteristic s t a T -
      characteristic (replace (s i) (t i) h ∘ s) (replace (s i) (t i) h ∘ t)
        (restricted (t i) (a i) s t a) T := by
  apply polynomial_ext_eventual
  filter_upwards [eventual_eval s t a (insert i T), eventual_eval s t a T,
    eventual_eval (replace (s i) (t i) h ∘ s) (replace (s i) (t i) h ∘ t)
      (restricted (t i) (a i) s t a) T] with n hnew hold hres
  rw [eval_sub,hnew,hold,hres]
  have eq := Fintype.card_congr (restrictionEquiv (n := n+1) (s i) (t i) h (a i) s t a T)
  simp only [Fintype.card_coe] at eq
  have part := partition_count (n := n+1) s t a T i
  omega

end SeatingAffineGraph
end

section

open Finset Polynomial

namespace SeatingAffineGraph

def envelope (v m j : ℕ) : ℤ := if v < j then 0 else m.choose (v-j)

lemma envelope_nonneg (v m j : ℕ) : 0 ≤ envelope v m j := by
  unfold envelope
  split <;> positivity

lemma envelope_mono (v m j : ℕ) : envelope v m j ≤ envelope v (m+1) j := by
  unfold envelope
  split
  · rfl
  · exact_mod_cast Nat.choose_le_choose _ (Nat.le_succ m)

lemma pascal_envelope (v m j : ℕ) :
    envelope (v+1) m j + envelope v m j = envelope (v+1) (m+1) j := by
  by_cases hj : v+1 < j
  · simp [envelope,hj,show v<j by omega]
  by_cases heq : v+1=j
  · subst j; simp [envelope]
  have small : j ≤ v := by omega
  have shift : v+1-j=(v-j)+1 := by omega
  simp [envelope, hj, Nat.not_lt.mpr small, shift, Nat.choose_succ_succ',add_comm]

lemma envelope_empty (v j : ℕ) : |((X ^ v : ℤ[X]).coeff j)| ≤ envelope v 0 j := by
  by_cases eq : v=j
  · subst j; simp [envelope]
  · simpa [Polynomial.coeff_X_pow,Ne.symm eq] using envelope_nonneg v 0 j

/-- The codimension-h coefficient in the circular forbidden-difference count is bounded by
the number of h-element sets of constraints. This bound is uniform over all integer offsets. -/
theorem coefficient_envelope {E : Type*} (T : Finset E) {V : Type*} [Fintype V]
    (s t : E → V) (a : E → ℤ) (j : ℕ) :
    |(characteristic s t a T).coeff j| ≤ envelope (Fintype.card V) T.card j := by
  classical
  induction T using Finset.induction_on generalizing V a with
  | empty =>
    rw [characteristic_empty,card_empty]
    exact envelope_empty _ _
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi]
    by_cases eq : s i = t i
    · by_cases zero : a i = 0
      · rw [characteristic_zero_loop _ _ _ _ _ eq zero]
        simpa using envelope_nonneg (Fintype.card V) (T.card+1) j
      · rw [characteristic_unequal_loop _ _ _ _ _ eq zero]
        exact (ih s t a).trans (envelope_mono ..)
    · rw [characteristic_deletion _ _ _ _ _ eq, coeff_sub]
      let W := {u : V // u ≠ t i}
      have size : Fintype.card V = Fintype.card W + 1 := by
        have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t i⟩
        have wc : Fintype.card W = Fintype.card V - 1 := by
          simp [W, Fintype.card_subtype_compl]
        omega
      have bound := ih (replace (s i) (t i) eq ∘ s) (replace (s i) (t i) eq ∘ t)
        (restricted (t i) (a i) s t a)
      apply (abs_sub _ _).trans
      calc
        _ ≤ envelope (Fintype.card V) T.card j + envelope (Fintype.card W) T.card j :=
          add_le_add (ih s t a) bound
        _ = envelope (Fintype.card V) (T.card+1) j := by rw [size, pascal_envelope]

theorem codimension_bound {E V : Type*} [Fintype V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (h : ℕ) (hh : h ≤ Fintype.card V) :
    |(characteristic s t a T).coeff (Fintype.card V - h)| ≤ (T.card.choose h : ℤ) := by
  have b := coefficient_envelope T s t a (Fintype.card V - h)
  simpa [envelope,show ¬Fintype.card V < Fintype.card V-h by omega,
    show Fintype.card V - (Fintype.card V-h) = h by omega] using b

theorem top_coefficient {E V : Type*} [Fintype V] (s t : E → V) (a : E → ℤ)
    (T : Finset E) (proper : ∀ e ∈ T, s e ≠ t e ∨ a e ≠ 0) :
    (characteristic s t a T).coeff (Fintype.card V) = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [characteristic_empty]
  | @insert i T hi ih =>
    have main := ih (fun e he => proper e (mem_insert_of_mem he))
    by_cases eq : s i = t i
    · have hn := (proper i (mem_insert_self ..)).resolve_left (not_not.mpr eq)
      rw [characteristic_unequal_loop _ _ _ _ _ eq hn,main]
    · rw [characteristic_deletion _ _ _ _ _ eq, coeff_sub, main]
      let W := {u : V // u ≠ t i}
      have small : Fintype.card W < Fintype.card V := by
        have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t i⟩
        simp [W, Fintype.card_subtype_compl,hn]
      have b := coefficient_envelope T (replace (s i) (t i) eq ∘ s) (replace (s i) (t i) eq ∘ t)
        (restricted (t i) (a i) s t a) (Fintype.card V)
      change _ ≤ envelope (Fintype.card W) T.card (Fintype.card V) at b
      simp only [envelope,if_pos small,abs_nonpos_iff] at b
      simp [b]

end SeatingAffineGraph
end

end

section


section

open Finset

namespace SeatingProfileSeries

def Bounded (a : ℕ → ℝ) (A : ℝ) := ∀ k, |a k| ≤ A^k

noncomputable def convolution (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), a i * b (k-i)

theorem bounded_convolution {a b : ℕ → ℝ} {A B : ℝ} (a0 : 0 ≤ A) (b0 : 0 ≤ B)
    (ha : Bounded a A) (hb : Bounded b B) : Bounded (convolution a b) (A+B) := by
  intro k
  unfold convolution
  rw [add_pow]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have le : i ≤ k := by simpa only [mem_range,Nat.lt_succ_iff] using hi
  have pos : (1:ℝ) ≤ k.choose i := by exact_mod_cast Nat.choose_pos le
  rw [abs_mul]
  calc
    _ ≤ A^i * B^(k-i) := mul_le_mul (ha _) (hb _) (abs_nonneg _) (pow_nonneg a0 _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) pos

theorem norm_term {a : ℕ → ℝ} {A x : ℝ} (ha : Bounded a A) (hx : 0 ≤ x) (k : ℕ) :
    ‖a k * x^k‖ ≤ (A*x)^k := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hx,mul_pow]
  exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg hx _)

theorem summable_norm {a : ℕ → ℝ} {A x : ℝ} (ha : Bounded a A) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (small : A*x < 1) : Summable fun k : ℕ => ‖a k * x^k‖ :=
  (summable_geometric_of_lt_one (mul_nonneg hA hx) small).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_term ha hx)

theorem series_convolution {a b : ℕ → ℝ} {x u v : ℝ}
    (na : Summable fun k => ‖a k*x^k‖) (nb : Summable fun k => ‖b k*x^k‖)
    (sa : HasSum (fun k => a k*x^k) u) (sb : HasSum (fun k => b k*x^k) v) :
    HasSum (fun k => convolution a b k * x^k) (u*v) := by
  have h := hasSum_sum_range_mul_of_summable_norm na nb
  rw [sa.tsum_eq,sb.tsum_eq] at h
  apply h.congr_fun
  intro k
  rw [convolution,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have eq : i+(k-i)=k := by simp at hi; omega
  symm
  calc
    a i * x^i * (b (k-i) * x^(k-i)) = a i * b (k-i) * (x^i*x^(k-i)) := by ring
    _ = _ := by rw [←pow_add,eq]

/-- Successively divide the starting series by 1−iX, for 0 ≤ i < v. -/
noncomputable def divided (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => a
  | v+1 => convolution (divided a v) (fun j => (v:ℝ)^j)

noncomputable def radiusCost (A : ℝ) (v : ℕ) : ℝ := A + ∑ i ∈ range v, (i:ℝ)

@[simp] lemma cost_zero (A : ℝ) : radiusCost A 0 = A := by simp [radiusCost]
lemma cost_succ (A : ℝ) (v : ℕ) : radiusCost A (v+1)=radiusCost A v+v := by
  simp [radiusCost,sum_range_succ,add_assoc]

lemma cost_nonneg {A : ℝ} (hA : 0≤A) (v : ℕ) : 0≤radiusCost A v := by
  unfold radiusCost; positivity

lemma cost_bound (A : ℝ) (v : ℕ) : radiusCost A v ≤ A+(v:ℝ)^2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [cost_succ, Nat.cast_succ]
    nlinarith [show (0:ℝ) ≤ v by positivity]

theorem divided_bound {a : ℕ → ℝ} {A : ℝ} (hA : 0≤A) (ha : Bounded a A) (v : ℕ) :
    Bounded (divided a v) (radiusCost A v) := by
  induction v with
  | zero => simpa [divided] using ha
  | succ v ih =>
    rw [cost_succ]
    exact bounded_convolution (cost_nonneg hA v) (Nat.cast_nonneg v) ih (fun j => by simp)

theorem divided_series {a : ℕ → ℝ} {A x u : ℝ} (hA : 0≤A) (ha : Bounded a A) (hx : 0≤x)
    (sa : HasSum (fun k => a k*x^k) u) (v : ℕ) (small : radiusCost A v*x < 1) :
    HasSum (fun k => divided a v k * x^k) (u * ∏ i ∈ range v, (1-(i:ℝ)*x)⁻¹) := by
  induction v with
  | zero => simpa [divided] using sa
  | succ v ih =>
    rw [cost_succ,add_mul] at small
    have hxv : 0≤(v:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx
    have hcx : 0≤radiusCost A v*x := mul_nonneg (cost_nonneg hA _) hx
    have small1 : radiusCost A v*x<1 := by linarith
    have small2 : (v:ℝ)*x<1 := by linarith
    have geom : HasSum (fun k : ℕ => (v:ℝ)^k*x^k) (1-(v:ℝ)*x)⁻¹ := by
      simpa only [←mul_pow] using hasSum_geometric_of_lt_one hxv small2
    have ng := summable_norm (a := fun k : ℕ => (v:ℝ)^k) (A := v)
      (fun k => by simp) (Nat.cast_nonneg v) hx small2
    simpa only [divided,prod_range_succ,mul_assoc] using series_convolution
      (summable_norm (divided_bound hA ha v) (cost_nonneg hA _) hx small1) ng (ih small1) geom

/-- A uniform remainder after keeping orders strictly below L, valid across profiles. -/
theorem remainder {a : ℕ → ℝ} {A x u : ℝ} (hA : 0 ≤ A) (ha : Bounded a A) (hx : 0 ≤ x)
    (small : A*x ≤ 1/2) (hs : HasSum (fun k => a k * x^k) u) (L : ℕ) :
    |u - ∑ k ∈ range L, a k * x^k| ≤ 2*(A*x)^L := by
  let q := A*x
  have q0 : 0 ≤ q := mul_nonneg hA hx
  have q1 : q < 1 := lt_of_le_of_lt small (by norm_num)
  have geo := summable_geometric_of_lt_one q0 q1
  have bound (i : ℕ) : ‖a (i+L)*x^(i+L)‖ ≤ q^L*q^i := by
    simpa [q,pow_add,mul_comm] using norm_term ha hx (i+L)
  have major := geo.mul_left (q^L)
  have ns := major.of_nonneg_of_le (fun i => norm_nonneg _) bound
  have part := hs.summable.sum_add_tsum_nat_add L
  rw [hs.tsum_eq] at part
  calc
    _ = ‖∑' i : ℕ, a (i+L)*x^(i+L)‖ := by rw [←part,Real.norm_eq_abs]; simp
    _ ≤ ∑' i : ℕ, ‖a (i+L)*x^(i+L)‖ := norm_tsum_le_tsum_norm ns
    _ ≤ ∑' i : ℕ, q^L*q^i := ns.tsum_le_tsum bound major
    _ = q^L*(1-q)⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one q0 q1]
    _ ≤ 2*q^L := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg q0 L)
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      change (2:ℝ)⁻¹ ≤ 1 - A*x
      linarith

end SeatingProfileSeries
end

section

open Finset Polynomial SeatingAffineGraph SeatingProfileSeries

namespace SeatingRationalProfiles

noncomputable def normalized (p : ℤ[X]) (u : ℕ) (j : ℕ) : ℝ :=
  if j ≤ u then (p.coeff (u-j) : ℝ) else 0

theorem series_normalized (p : ℤ[X]) (u : ℕ) (hd : p.natDegree ≤ u) {r : ℝ} (hr : r ≠ 0) :
    HasSum (fun k => normalized p u k * r⁻¹^k) (p.eval₂ (Int.castRingHom ℝ) r / r^u) := by
  have sum : (∑ k ∈ range (u+1), normalized p u k*r⁻¹^k) =
      p.eval₂ (Int.castRingHom ℝ) r / r^u := by
    rw [eval₂_eq_sum_range' _ (by omega : p.natDegree<u+1), Finset.sum_div]
    rw [←Finset.sum_range_reflect (fun i => (Int.castRingHom ℝ) (p.coeff i) * r^i / r^u) (u+1)]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ u := by simpa only [mem_range,Nat.lt_succ_iff] using hi
    simp only [normalized,if_pos hi',Nat.add_sub_cancel,Int.coe_castRingHom,inv_pow]
    rw [show r^u = r^(u-i)*r^i from by rw [←pow_add, Nat.sub_add_cancel hi']]
    field_simp
  rw [←sum]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp [normalized, show ¬k≤u by simp at hk; omega]

theorem characteristic_degree {V E : Type*} [Fintype V] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    (characteristic s t a T).natDegree ≤ Fintype.card V := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have h := coefficient_envelope T s t a j
  simpa [envelope,hj] using h

theorem normalized_bound {V E : Type*} [Fintype V] (s t : E → V) (a : E → ℤ) (T : Finset E) :
    Bounded (normalized (characteristic s t a T) (Fintype.card V)) (T.card : ℝ) := by
  intro j
  by_cases hj : j ≤ Fintype.card V
  · simp only [normalized,if_pos hj]
    have h := codimension_bound s t a T j hj
    have h' : |((characteristic s t a T).coeff (Fintype.card V-j) : ℤ)| ≤ (T.card : ℤ)^j :=
      h.trans (by exact_mod_cast Nat.choose_le_pow T.card j)
    exact_mod_cast h'
  · simp [normalized,hj]

/-- A single bound, depending on the number of forbidden equations and the number of prescribed
vertices, controls the expansion error uniformly over the integer offsets and the modulus. -/
theorem profile_remainder {V E : Type*} [Fintype V] {n : ℕ} [NeZero n]
    (s t : E → V) (a : E → ℤ) (T : Finset E) (M : ℤ) (hM : 0≤M) (ha : ∀ i∈T, |a i| ≤ M)
    (lift : (2*(Fintype.card V:ℤ)+1)*M < (n:ℤ)) (v L : ℕ)
    (small : radiusCost (T.card : ℝ) v / n ≤ 1/2) :
    let b := divided (normalized (characteristic s t a T) (Fintype.card V)) v
    let x := (n:ℝ)⁻¹
    |((avoided (n := n) s t a T).card : ℝ) / (n:ℝ)^Fintype.card V *
        (∏ i ∈ range v, (1-(i:ℝ)*x)⁻¹) - ∑ j ∈ range L, b j*x^j|
      ≤ 2 * (radiusCost (T.card : ℝ) v / n)^L := by
  let p := characteristic s t a T
  let A : ℝ := T.card
  let u := Fintype.card V
  let x := (n:ℝ)⁻¹
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have nr : 0 ≤ x := by dsimp [x]; positivity
  have bnd := normalized_bound s t a T
  have start := series_normalized p u (characteristic_degree s t a T) hn
  have cast : p.eval₂ (Int.castRingHom ℝ) (n:ℝ) = ((avoided (n := n) s t a T).card : ℝ) := by
    have h := congrArg (Int.castRingHom ℝ) (eval_characteristic s t a T M hM ha lift)
    rw [Polynomial.eval,Polynomial.hom_eval₂] at h
    simpa [p] using h
  rw [cast] at start
  have small' : radiusCost A v*x ≤ 1/2 := by simpa only [A,x,div_eq_mul_inv] using small
  have series := divided_series (Nat.cast_nonneg T.card) bnd nr start v (lt_of_le_of_lt small' (by norm_num))
  simpa only [A,x,div_eq_mul_inv] using remainder (cost_nonneg (Nat.cast_nonneg T.card) v)
    (divided_bound (Nat.cast_nonneg T.card) bnd v) nr small' series L

end SeatingRationalProfiles
end

section

open Finset SeatingAffineGraph

namespace SeatingPlacement

structure Point (V : Type*) where
  coordinate : V
  offset : ℤ

def place {n : ℕ} {V : Type*} (f : V → ZMod n) (p : Point V) : ZMod n :=
  f p.coordinate + (p.offset : ZMod n)

structure Pattern (D V : Type*) where
  domain : D → Point V
  image : D → Point V
  moving : Finset D

variable {D V : Type*} (P : Pattern D V)

abbrev Distinct (D : Type*) := {p : D × D // p.1 ≠ p.2}
abbrev Event := (Distinct D ⊕ Distinct D) ⊕ ↥P.moving

def ends : Event P → Point V × Point V
  | .inl (.inl ij) => (P.domain ij.val.1, P.domain ij.val.2)
  | .inl (.inr ij) => (P.image ij.val.1, P.image ij.val.2)
  | .inr i => (P.domain i.val, P.image i.val)

def source (e : Event P) := (ends P e).1.coordinate
def target (e : Event P) := (ends P e).2.coordinate
def offset (e : Event P) := (ends P e).1.offset - (ends P e).2.offset

def Valid {n : ℕ} (f : V → ZMod n) : Prop :=
  Function.Injective (fun i => place f (P.domain i)) ∧
  Function.Injective (fun i => place f (P.image i)) ∧
  ∀ i ∈ P.moving, place f (P.domain i) ≠ place f (P.image i)

theorem hit_iff {n : ℕ} (f : V → ZMod n) (e : Event P) :
    f (target P e) - f (source P e) = (offset P e : ZMod n) ↔
      place f (ends P e).1 = place f (ends P e).2 := by
  simp only [target,source,offset,place,Int.cast_sub]
  constructor <;> intro h <;> linear_combination -h

theorem valid_iff {n : ℕ} (f : V → ZMod n) :
    Valid P f ↔ ∀ e : Event P, f (target P e)-f (source P e) ≠ (offset P e : ZMod n) := by
  constructor
  · rintro ⟨hd,hi,hm⟩ (e|i) he
    · rcases e with ij|ij
      · exact ij.property (hd ((hit_iff ..).mp he))
      · exact ij.property (hi ((hit_iff ..).mp he))
    · exact hm i.val i.property ((hit_iff ..).mp he)
  · intro avoids
    refine ⟨fun {i j} eq => ?_, fun {i j} eq => ?_, fun i h e => ?_⟩
    · by_contra h
      exact avoids (.inl (.inl ⟨(i,j),h⟩)) ((hit_iff ..).mpr eq)
    · by_contra h
      exact avoids (.inl (.inr ⟨(i,j),h⟩)) ((hit_iff ..).mpr eq)
    · exact avoids (.inr ⟨i,h⟩) ((hit_iff ..).mpr e)

noncomputable def placements {n : ℕ} [NeZero n] [Fintype V] : Finset (V → ZMod n) := by
  classical exact univ.filter (Valid P)

theorem placements_eq {n : ℕ} [NeZero n] [Fintype D] [Fintype V] :
    placements (n := n) P = by
      classical exact avoided (n := n) (source P) (target P) (offset P) univ := by
  classical
  ext f
  simp [placements,valid_iff]

lemma event_bound [Fintype D] : Nat.card (Event P) ≤ 2*Fintype.card D^2+Fintype.card D := by
  classical
  have h := Fintype.card_le_of_injective (@Subtype.val (D×D) (fun e => e.1≠e.2)) Subtype.val_injective
  have c := P.moving.card_le_univ
  simp only [Fintype.card_prod] at h
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe,Event,pow_two]
  change Fintype.card (Distinct D) ≤ Fintype.card D * Fintype.card D at h
  omega

lemma offset_bound {M : ℤ} (hd : ∀ i, (P.domain i).offset ∈ Set.Icc 0 M)
    (hi : ∀ i, (P.image i).offset ∈ Set.Icc 0 M) (e : Event P) : |offset P e| ≤ M := by
  have difference {x y : ℤ} (a : x ∈ Set.Icc 0 M) (b : y ∈ Set.Icc 0 M) : |x-y| ≤ M :=
    abs_le.mpr ⟨by linarith [a.1,b.2], by linarith [a.2,b.1]⟩
  obtain (ij|ij)|i := e
  · exact difference (hd ij.val.1) (hd ij.val.2)
  · exact difference (hi ij.val.1) (hi ij.val.2)
  · exact difference (hd i.val) (hi i.val)

end SeatingPlacement
end

section

open Finset

namespace SeatingPlacement

theorem extend_injections {D K : Type*} [Fintype D] [Fintype K] (s t : D → K)
    (hs : Function.Injective s) (ht : Function.Injective t) :
    ∃ p : Equiv.Perm K, ∀ i, p (s i) = t i := by
  classical
  let l := Equiv.ofInjective s hs
  let r := Equiv.ofInjective t ht
  let left := l.symm.trans r
  let right : {x : K // x ∉ Set.range s} ≃ {x : K // x ∉ Set.range t} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype_compl]
      rw [←Fintype.card_congr l, ←Fintype.card_congr r])
  refine ⟨Equiv.subtypeCongr left right, fun i => ?_⟩
  have hi : (l i).val=s i := rfl
  rw [←hi]
  change (Equiv.sumCompl (fun x => x∈Set.range t))
    ((Equiv.sumCongr left right) ((Equiv.sumCompl (fun x => x∈Set.range s)).symm (l i).val)) = _
  rw [Equiv.sumCompl_symm_apply_of_pos (l i).property]
  simp [left,r,l]

/-- Any injective matching between two named lists of d positions has (n−d)! extensions. -/
theorem matching_count {D K : Type*} [Fintype D] [Fintype K] [DecidableEq K] (s t : D → K)
    (hs : Function.Injective s) (ht : Function.Injective t) :
    (by classical exact (univ.filter fun p : Equiv.Perm K => ∀ i, p (s i) = t i).card) =
      (Fintype.card K - Fintype.card D).factorial := by
  classical
  obtain ⟨q,hq⟩ := extend_injections s t hs ht
  let B := univ.image s
  have nB : B.card=Fintype.card D := by simp [B,card_image_of_injective _ hs]
  have same : (univ.filter fun p : Equiv.Perm K => ∀ i, p (s i) = t i) =
      univ.filter fun p : Equiv.Perm K => ∀ x∈B, p x=q x := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (h i).trans (hq i).symm
    · intro h i
      exact (h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).trans (hq i)
  rw [same,SeatingObservationFibers.agreement,nB]

variable {D V : Type*} [Fintype D] [Fintype V] (P : Pattern D V)

noncomputable def matched {n : ℕ} [NeZero n] :
    Finset ((V → ZMod n) × Equiv.Perm (ZMod n)) := by
  classical
  exact (placements P ×ˢ univ).filter (fun z => ∀ i : D,
    z.2 (place z.1 (P.domain i)) = place z.1 (P.image i))

theorem matched_card {n : ℕ} [NeZero n] :
    (matched (n := n) P).card = (placements (n := n) P).card * (n-Fintype.card D).factorial := by
  classical
  have maps : ∀ z ∈ matched (n := n) P, z.1 ∈ placements P :=
    fun z hz => (mem_product.mp (mem_filter.mp hz).1).1
  rw [card_eq_sum_card_fiberwise (t := placements P) (f := Prod.fst) maps]
  calc
    _ = ∑ _f ∈ placements (n := n) P, (n-Fintype.card D).factorial := by
      apply sum_congr rfl
      intro f hf
      let perms := univ.filter (fun p : Equiv.Perm (ZMod n) =>
        ∀ i, p (place f (P.domain i)) = place f (P.image i))
      let emb : Equiv.Perm (ZMod n) ↪ ((V → ZMod n) × Equiv.Perm (ZMod n)) :=
        ⟨fun p => (f,p), fun _ _ eq => congrArg Prod.snd eq⟩
      have fiber : ((matched P).filter fun z => z.1=f) = perms.map emb := by
        ext z
        obtain ⟨g,p⟩ := z
        by_cases hg : g = f
        · subst g
          simp [matched,perms,hf]
          constructor
          · intro hp; exact ⟨p,hp,rfl⟩
          · rintro ⟨q,hq,eq⟩
            have e : q=p := congrArg Prod.snd eq
            simpa [←e] using hq
        · simp [matched,perms,hg]
          intro q _ eq
          exact hg (congrArg Prod.fst eq).symm
      rw [fiber,card_map]
      have ok := (mem_filter.mp hf).2
      have c := matching_count (fun i => place f (P.domain i)) (fun i => place f (P.image i)) ok.1 ok.2.1
      simpa [perms,ZMod.card] using c
    _ = _ := by simp

end SeatingPlacement
end

section

open Finset SeatingPlacement SeatingAffineGraph

namespace SeatingRods

variable {F R : Type*}

abbrev Index (F R : Type*) (length : R → ℕ) := F ⊕ (i : R) × Fin (length i + 1)
abbrev Coord (F R : Type*) := F ⊕ (R × Bool)

def domain (F : Type*) (length : R → ℕ) : Index F R length → Point (Coord F R)
  | .inl f => ⟨.inl f,0⟩
  | .inr ⟨i,j⟩ => ⟨.inr (i,false),j.val⟩

def imagePt (F : Type*) (length : R → ℕ) (sign : R → Bool) : Index F R length → Point (Coord F R)
  | .inl f => ⟨.inl f,0⟩
  | .inr ⟨i,j⟩ => ⟨.inr (i,true),if sign i then (j.val:ℤ) else (length i:ℤ)-j.val⟩

variable [Fintype F] [Fintype R]

noncomputable def pattern (F : Type*) [Fintype F] (length : R → ℕ) (sign : R → Bool) :
    Pattern (Index F R length) (Coord F R) where
  domain := domain F length
  image := imagePt F length sign
  moving := univ.filter (fun i => i.isRight = true)

omit [Fintype F] in
lemma total_ge (length : R → ℕ) (i : R) : length i ≤ ∑ j, length j :=
  single_le_sum (fun j _ => Nat.zero_le (length j)) (mem_univ i)

lemma index_card (length : R → ℕ) :
    Fintype.card (Index F R length) = Fintype.card F + (∑ i, length i) + Fintype.card R := by
  classical
  simp [Index,Fintype.card_sigma,sum_add_distrib,add_assoc]

lemma coord_card : Fintype.card (Coord F R) = Fintype.card F + 2 * Fintype.card R := by
  simp [Coord,Fintype.card_prod,mul_comm]

lemma all_offsets (length : R → ℕ) (sign : R → Bool) (e : Event (pattern F length sign)) :
    |offset (pattern F length sign) e| ≤ ((∑ i, length i : ℕ) : ℤ) := by
  apply offset_bound
  · rintro (f|⟨i,j⟩)
    · exact ⟨le_rfl,by positivity⟩
    · change 0 ≤ (j.val:ℤ) ∧ (j.val:ℤ) ≤ _
      exact ⟨by positivity,by exact_mod_cast (Nat.le_of_lt_succ j.isLt).trans (total_ge length i)⟩
  · rintro (f|⟨i,j⟩)
    · exact ⟨le_rfl,by positivity⟩
    · change (if sign i then (j.val:ℤ) else (length i:ℤ)-j.val) ∈ Set.Icc _ _
      have h := total_ge length i
      have h' := j.isLt
      cases sign i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Set.mem_Icc] <;> omega

omit [Fintype F] [Fintype R] in
private theorem injective_domain (length : R → ℕ) :
    Function.Injective (domain F length) := by
  rintro (f|⟨i,j⟩) (g|⟨k,l⟩) eq
  · congr 1; exact Sum.inl.inj (congrArg Point.coordinate eq)
  · have h := congrArg Point.coordinate eq; simp [domain] at h
  · have h := congrArg Point.coordinate eq; simp [domain] at h
  · have r : i=k := congrArg Prod.fst (Sum.inr.inj (congrArg Point.coordinate eq))
    subst k
    have e : (j.val:ℤ) = l.val := congrArg Point.offset eq
    have same : j=l := Fin.ext (by exact_mod_cast e)
    subst l; rfl

omit [Fintype F] [Fintype R] in
private theorem injective_image (length : R → ℕ) (sign : R → Bool) :
    Function.Injective (imagePt F length sign) := by
  rintro (f|⟨i,j⟩) (g|⟨k,l⟩) eq
  · congr 1; exact Sum.inl.inj (congrArg Point.coordinate eq)
  · have h := congrArg Point.coordinate eq; simp [imagePt] at h
  · have h := congrArg Point.coordinate eq; simp [imagePt] at h
  · have r : i=k := congrArg Prod.fst (Sum.inr.inj (congrArg Point.coordinate eq))
    subst k
    have e := congrArg Point.offset eq
    change (if sign i then (j.val:ℤ) else (length i:ℤ)-j.val) =
      (if sign i then (l.val:ℤ) else (length i:ℤ)-l.val) at e
    have same : j=l := Fin.ext (by cases hb : sign i <;> simp [hb] at e <;> omega)
    subst l; rfl

theorem proper (length : R → ℕ) (sign : R → Bool) (e : Event (pattern F length sign)) :
    source (pattern F length sign) e ≠ target (pattern F length sign) e ∨
      offset (pattern F length sign) e ≠ 0 := by
  obtain (ij|ij)|i := e
  · by_contra! h
    have same : domain F length ij.val.1 = domain F length ij.val.2 := by
      cases h1 : domain F length ij.val.1 with | mk x a =>
        cases h2 : domain F length ij.val.2 with | mk y b =>
          change (domain F length ij.val.1).coordinate = (domain F length ij.val.2).coordinate ∧
            (domain F length ij.val.1).offset - (domain F length ij.val.2).offset=0 at h
          simpa [h1,h2,sub_eq_zero] using h
    exact ij.property (injective_domain length same)
  · by_contra! h
    have same : imagePt F length sign ij.val.1 = imagePt F length sign ij.val.2 := by
      cases h1 : imagePt F length sign ij.val.1 with | mk x a =>
        cases h2 : imagePt F length sign ij.val.2 with | mk y b =>
          change (imagePt F length sign ij.val.1).coordinate = (imagePt F length sign ij.val.2).coordinate ∧
            (imagePt F length sign ij.val.1).offset - (imagePt F length sign ij.val.2).offset=0 at h
          simpa [h1,h2,sub_eq_zero] using h
    exact ij.property (injective_image length sign same)
  · left
    obtain ⟨i,hi⟩ := i
    obtain f|⟨r,j⟩ := i
    · simp [pattern] at hi
    · simp [source,target,ends,pattern,domain,imagePt]

end SeatingRods
end

section

open Finset Polynomial SeatingPlacement SeatingAffineGraph SeatingProfileSeries SeatingRationalProfiles

namespace SeatingPlacement

theorem falling_ratio {n : ℕ} (hn : n ≠ 0) (v : ℕ) (hv : v≤n) :
    (n:ℝ)^v * (n-v).factorial / n.factorial = ∏ i ∈ range v, (1-(i:ℝ)*(n:ℝ)⁻¹)⁻¹ := by
  have fn : (n.factorial:ℝ) ≠ 0 := by positivity
  have rn : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  induction v with
  | zero => simp [fn]
  | succ v ih =>
    have hl : v<n := by omega
    have diff : (n:ℝ) - v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
    have fact : ((n-v).factorial:ℝ) = ((n:ℝ)-v)*(n-(v+1)).factorial := by
      have sub : n-v=(n-(v+1))+1 := by omega
      rw [sub, Nat.factorial_succ, Nat.cast_mul]
      congr 1
      rw [←sub,Nat.cast_sub (by omega)]
    rw [prod_range_succ,←ih hl.le,fact,pow_succ]
    field_simp [rn,fn,diff]

variable {D V : Type*} [Fintype D] [Fintype V] (P : Pattern D V)

noncomputable def polynomial : ℤ[X] := by
  classical exact characteristic (source P) (target P) (offset P) univ

noncomputable def jet (j : ℕ) : ℝ := divided (normalized (polynomial P) (Fintype.card V)) (Fintype.card D) j

noncomputable def cost : ℝ := radiusCost (Nat.card (Event P) : ℝ) (Fintype.card D)

omit [Fintype V] in
theorem cost_bound : cost P ≤ 3*(Fintype.card D:ℝ)^2 + Fintype.card D := by
  have h := SeatingProfileSeries.cost_bound (Nat.card (Event P):ℝ) (Fintype.card D)
  have b : (Nat.card (Event P):ℝ) ≤ 2*(Fintype.card D:ℝ)^2+Fintype.card D := by
    exact_mod_cast event_bound P
  unfold cost
  linarith

theorem match_remainder {n : ℕ} [NeZero n] (hv : Fintype.card D ≤ n)
    (M : ℤ) (hM : 0 ≤ M) (ha : ∀ e, |offset P e| ≤ M)
    (hn : (2*(Fintype.card V:ℤ)+1)*M < (n:ℤ)) (L : ℕ)
    (small : cost P / n ≤ 1/2) :
    |((matched (n := n) P).card:ℝ) / n.factorial * ((n:ℝ)^(Fintype.card D)/(n:ℝ)^(Fintype.card V)) -
        ∑ j ∈ range L, jet P j * (n:ℝ)⁻¹^j| ≤ 2*(cost P/n)^L := by
  classical
  have c : cost P = radiusCost ((univ : Finset (Event P)).card : ℝ) (Fintype.card D) := by
    simp [cost, Nat.card_eq_fintype_card]
  have exp := profile_remainder (n:=n) (source P) (target P) (offset P) univ M hM
    (fun e _ => ha e) hn (Fintype.card D) L (c ▸ small)
  rw [matched_card,Nat.cast_mul,placements_eq]
  have normeq (z : ℝ) : z*(n-Fintype.card D).factorial/n.factorial *
      ((n:ℝ)^(Fintype.card D)/(n:ℝ)^(Fintype.card V)) =
      z/(n:ℝ)^(Fintype.card V) * ∏ i ∈ range (Fintype.card D), (1-(i:ℝ)*(n:ℝ)⁻¹)⁻¹ := by
    rw [←falling_ratio (NeZero.ne n) _ hv]; ring
  rw [normeq,c]
  exact exp

end SeatingPlacement
end

end

section


section

open Finset

namespace SeatingRunCoordinates

variable {n : ℕ} [NeZero n]

structure Marked (n : ℕ) where
  edges : Finset (ZMod n)
  gap : ZMod n
  free : gap ∉ edges

variable (G : Marked n)

def roots := G.edges.filter (fun x => x-1 ∉ G.edges)
def touched := G.edges ∪ G.edges.image (fun x => x+1)

private theorem forward_exists (x : ZMod n) : ∃ j : ℕ, x + j ∉ G.edges := by
  use (G.gap-x).val
  simpa [ZMod.natCast_zmod_val] using G.free

private theorem backward_exists (x : ZMod n) : ∃ j : ℕ, x - (j+1:ℕ) ∉ G.edges := by
  use (x-1-G.gap).val
  convert G.free using 1
  push_cast
  rw [ZMod.natCast_zmod_val]; abel

noncomputable def length (x : ZMod n) := Nat.find (forward_exists G x)
noncomputable def back (x : ZMod n) := Nat.find (backward_exists G x)

theorem ending (x : ZMod n) : x+(length G x : ℕ) ∉ G.edges := Nat.find_spec (forward_exists G x)
theorem preceding (x : ZMod n) : x-((back G x+1:ℕ):ZMod n) ∉ G.edges := Nat.find_spec (backward_exists G x)

theorem before_end (x : ZMod n) {j : ℕ} (h : j < length G x) : x + j ∈ G.edges :=
  not_not.mp (Nat.find_min _ h)

theorem before_back (x : ZMod n) {j : ℕ} (h : j < back G x) : x - ((j+1:ℕ):ZMod n) ∈ G.edges :=
  not_not.mp (Nat.find_min _ h)

theorem length_lt (x : ZMod n) : length G x < n :=
  (Nat.find_min' (forward_exists G x) (m := (G.gap-x).val)
    (by simpa [ZMod.natCast_zmod_val] using G.free)).trans_lt (ZMod.val_lt _)

theorem length_pos {x : ZMod n} (hx : x∈G.edges) : 0 < length G x := by
  by_contra! zero
  have h := ending G x
  simp [Nat.eq_zero_of_le_zero zero,hx] at h

/-- A point j positions into a run, including its terminal vertex, reconstructs j as the
backward distance to the first missing edge. This also proves uniqueness at wrap-around. -/
theorem back_index (r : ↥(roots G)) (j : ℕ) (hj : j ≤ length G r.val) :
    back G (r.val+j) = j := by
  have rootgap := (mem_filter.mp r.property).2
  apply le_antisymm
  · apply Nat.find_min' (backward_exists G _)
    convert rootgap using 1
    push_cast; abel
  · by_contra! smaller
    let k := back G (r.val+j)
    have kh : k+1≤j := smaller
    have loc := before_end G r.val (show j-(k+1)<length G r.val by omega)
    have ng := preceding G (r.val+j)
    apply ng
    change r.val+j-((k+1:ℕ):ZMod n) ∈ G.edges
    rw [add_sub_assoc,←Nat.cast_sub kh]
    exact loc

theorem cover_edge {x : ZMod n} (hx : x∈G.edges) :
    ∃ r : ↥(roots G), ∃ j : Fin (length G r.val), r.val+j.val=x := by
  let b := back G x
  let y := x-b
  have seg (i : ℕ) (hi : i ≤ b) : y+i ∈ G.edges := by
    by_cases eq : i=b
    · simpa [y,eq] using hx
    · have h := before_back G x (show b-i-1 < back G x by change b-i-1<b; omega)
      have cut : b-i-1+1=b-i := by omega
      rw [cut,Nat.cast_sub hi] at h
      have loc : y+(i:ZMod n)=x-((b:ZMod n)-i) := by dsimp [y]; abel
      rwa [loc]
  have yin : y∈G.edges := by simpa using seg 0 (Nat.zero_le _)
  have yprev : y-1 ∉ G.edges := by
    convert preceding G x using 1
    dsimp [y,b]; push_cast; abel
  let r : ↥(roots G) := ⟨y,mem_filter.mpr ⟨yin,yprev⟩⟩
  have le : b<length G r.val := by
    by_contra! hn
    exact ending G y (seg (length G y) hn)
  exact ⟨r,⟨b,le⟩,by change x-b+b=x; abel⟩

theorem cover_vertex {x : ZMod n} (hx : x∈touched G) :
    ∃ r : ↥(roots G), ∃ j : Fin (length G r.val+1), r.val+j.val=x := by
  rcases mem_union.mp hx with he|he
  · obtain ⟨r,j,h⟩ := cover_edge G he
    exact ⟨r,j.castSucc,h⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨r,j,h⟩ := cover_edge G hz
    refine ⟨r,j.succ,?_⟩
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,←add_assoc,h]

theorem indices_unique (r s : ↥(roots G)) (i j : ℕ)
    (hi : i ≤ length G r.val) (hj : j ≤ length G s.val)
    (same : r.val+(i:ZMod n) = s.val+j) : r=s ∧ i=j := by
  have dist := congrArg (back G) same
  rw [back_index G r i hi,back_index G s j hj] at dist
  subst j
  exact ⟨Subtype.ext (add_right_cancel same),rfl⟩

end SeatingRunCoordinates
end

section

open Finset

namespace SeatingRunCoordinates

variable {n : ℕ} [NeZero n] (G : Marked n)

private theorem record_injective {L : ↥(roots G) → ℕ} (bound : ∀ r, L r ≤ length G r.val+1) :
    Function.Injective (fun p : (r : ↥(roots G)) × Fin (L r) => p.1.val+(p.2.val:ZMod n)) := by
    rintro ⟨r,i⟩ ⟨s,j⟩ eq
    obtain ⟨same,num⟩ := indices_unique G r s i.val j.val
      (by have := i.isLt; have := bound r; omega)
      (by have := j.isLt; have := bound s; omega) eq
    subst s
    have e : i=j := Fin.ext num
    subst j; rfl

noncomputable def edgeEquiv : ((r : ↥(roots G)) × Fin (length G r.val)) ≃ ↥G.edges := by
  let f (p : (r : ↥(roots G)) × Fin (length G r.val)) : ↥G.edges :=
    ⟨p.1.val+p.2.val,before_end G _ p.2.isLt⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    exact record_injective G (fun _ => Nat.le_succ _) (congrArg Subtype.val eq)
  · intro x
    obtain ⟨r,j,h⟩ := cover_edge G x.property
    exact ⟨⟨r,j⟩,Subtype.ext h⟩

theorem marked_sum : (∑ r : ↥(roots G), length G r.val) = G.edges.card := by
  simpa [Fintype.card_sigma] using Fintype.card_congr (edgeEquiv G)

theorem index_touched (r : ↥(roots G)) (j : ℕ) (hj : j≤length G r.val) : r.val+j∈touched G := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    exact mem_union_left _ (mem_filter.mp r.property).1
  | succ j =>
    exact mem_union_right _ (mem_image.mpr ⟨r.val+j,before_end G _ (by omega),by push_cast; abel⟩)

noncomputable def vertexEquiv : ((r : ↥(roots G)) × Fin (length G r.val+1)) ≃ ↥(touched G) := by
  let f (p : (r : ↥(roots G)) × Fin (length G r.val+1)) : ↥(touched G) :=
    ⟨p.1.val+p.2.val,index_touched G _ _ (Nat.le_of_lt_succ p.2.isLt)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    exact record_injective G (fun _ => le_rfl) (congrArg Subtype.val eq)
  · intro x
    obtain ⟨r,j,h⟩ := cover_vertex G x.property
    exact ⟨⟨r,j⟩,Subtype.ext h⟩

theorem touched_card : (touched G).card = G.edges.card + (roots G).card := by
  have h := Fintype.card_congr (vertexEquiv G)
  simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,mul_one,marked_sum] at h
  exact h.symm

end SeatingRunCoordinates
end

section

namespace SeatingRunCoordinates

variable {n : ℕ} [NeZero n] (G : Marked n)

def Preserves (p : Equiv.Perm (ZMod n)) := ∀ x ∈ G.edges, p (x+1)=p x+1 ∨ p (x+1)=p x-1

private lemma propagate {A : Type*} [AddCommGroup A] (f : ℕ → A) (w : A) (L : ℕ)
    (first : f 1 = f 0+w)
    (step : ∀ k<L, f (k+1)=f k+w ∨ f (k+1)=f k-w)
    (noReturn : ∀ k, k+2≤L → f (k+2) ≠ f k) : ∀ k<L, f (k+1)=f k+w := by
  intro k
  induction k with
  | zero => exact fun _ => first
  | succ k ih =>
    intro hk
    apply (step (k+1) hk).resolve_right
    intro reverse
    apply noReturn k (by omega)
    rw [reverse,ih (by omega),add_sub_cancel_right]

noncomputable def positive (p : Equiv.Perm (ZMod n)) (x : ZMod n) : Bool :=
  decide (p (x+1) = p x+1)

theorem straight (hn : 2<n) (p : Equiv.Perm (ZMod n)) (hp : Preserves G p)
    (r : ↥(roots G)) (j : ℕ) (hj : j ≤ length G r.val) :
    p (r.val+j) = if positive p r.val then p r.val+j else p r.val-j := by
  let f := fun k : ℕ => p (r.val+k)
  let L := length G r.val
  have hL : 0<L := length_pos G (Finset.mem_filter.mp r.property).1
  have step (k : ℕ) (hk : k<L) : f (k+1)=f k+1 ∨ f (k+1)=f k-1 := by
    simpa [f,Nat.cast_succ,←add_assoc] using hp _ (before_end G r.val hk)
  have noReturn (k : ℕ) (_hk : k+2 ≤ L) : f (k+2) ≠ f k := by
    intro h
    have h := p.injective h
    change r.val+((k+2:ℕ):ZMod n) = r.val+k at h
    have two : (2:ZMod n)=0 := by push_cast at h; linear_combination h
    have dv : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast two)
    exact (Nat.le_of_dvd (by decide : 0<2) dv).not_gt hn
  have firstEq : f 1=f 0+1 ↔ p (r.val+1)=p r.val+1 := by simp [f]
  have accumulate (w : ZMod n) (h : ∀ k<L, f (k+1)=f k+w) : ∀ i≤L, f i = f 0 + i • w := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro he
      rw [h i (by omega),ih (by omega),succ_nsmul,add_assoc]
  by_cases sign : p (r.val+1)=p r.val+1
  · have h := accumulate 1 (propagate f 1 L (firstEq.mpr sign) step noReturn) j hj
    simpa [positive,sign,f] using h
  · have back : f 1=f 0-1 := (step 0 hL).resolve_left (firstEq.not.mpr sign)
    have h := accumulate (-1) (propagate f (-1) L (by simpa [sub_eq_add_neg] using back)
      (fun k hk => by simpa [sub_eq_add_neg] using (step k hk).symm) noReturn) j hj
    simpa [positive,sign,f,sub_eq_add_neg] using h

noncomputable def imageStart (p : Equiv.Perm (ZMod n)) (r : ↥(roots G)) :=
  if positive p r.val then p r.val else p (r.val+(length G r.val:ℕ))

theorem image_coordinates (hn : 2<n) (p : Equiv.Perm (ZMod n)) (hp : Preserves G p)
    (r : ↥(roots G)) (j : Fin (length G r.val+1)) :
    p (r.val+j.val) = imageStart G p r +
      ((if positive p r.val then (j.val:ℤ) else (length G r.val:ℤ)-j.val) : ZMod n) := by
  have h := straight G hn p hp r j.val (Nat.le_of_lt_succ j.isLt)
  have e := straight G hn p hp r (length G r.val) le_rfl
  cases s : positive p r.val
  · simp only [s,imageStart,Bool.false_eq_true,ite_false,Int.cast_natCast] at h e ⊢
    rw [e,h]; abel
  · simpa [imageStart,s] using h

end SeatingRunCoordinates
end

section

open Finset SeatingRunCoordinates

namespace SeatingRodGeometry

variable {n : ℕ} [NeZero n] {R : Type*} [Fintype R]

structure Layout (R : Type*) (n : ℕ) where
  length : R → ℕ
  positive : ∀ r, 0 < length r
  start : R → ZMod n
  disjoint : Function.Injective (fun i : (r : R) × Fin (length r+1) => start i.1+(i.2.val:ZMod n))

variable (Q : Layout R n)

def point (r : R) (j : ℕ) : ZMod n := Q.start r+j

noncomputable def edges : Finset (ZMod n) := by
  classical exact univ.image (fun i : (r : R) × Fin (Q.length r) => point Q i.1 i.2.val)

omit [NeZero n] in
@[simp] lemma mem_edges (x : ZMod n) : x ∈ edges Q ↔ ∃ r : R, ∃ j : Fin (Q.length r), point Q r j.val=x := by
  classical simp [edges]

omit [NeZero n] [Fintype R] in
lemma unique (r s : R) {i j : ℕ} (hi : i ≤ Q.length r) (hj : j ≤ Q.length s)
    (eq : point Q r i = point Q s j) : r=s ∧ i=j := by
  let x : (r : R) × Fin (Q.length r+1) := ⟨r,⟨i,by omega⟩⟩
  let y : (r : R) × Fin (Q.length r+1) := ⟨s,⟨j,by omega⟩⟩
  have hxy : x=y := Q.disjoint eq
  exact ⟨congrArg Sigma.fst hxy,congrArg (fun z => z.2.val) hxy⟩

omit [NeZero n] [Fintype R] in
lemma start_injective : Function.Injective Q.start := by
  intro r s eq
  exact (unique Q r s (Nat.zero_le _) (Nat.zero_le _) (by simpa [point] using eq)).1

omit [NeZero n] in
lemma cardinal : (edges Q).card = ∑ r, Q.length r := by
  classical
  have inj : Function.Injective (fun i : (r : R) × Fin (Q.length r) => point Q i.1 i.2.val) := by
    rintro ⟨r,i⟩ ⟨s,j⟩ eq
    obtain ⟨hr,num⟩ := unique Q r s i.isLt.le j.isLt.le eq
    subst s
    have same : i=j := Fin.ext num
    subst j; rfl
  simp [edges,card_image_of_injective _ inj,Fintype.card_sigma]

omit [NeZero n] in
lemma inside (r : R) {i : ℕ} (hi : i<Q.length r) : point Q r i ∈ edges Q :=
  (mem_edges Q _).mpr ⟨r,⟨i,hi⟩,rfl⟩

omit [NeZero n] in
lemma terminal (r : R) : point Q r (Q.length r) ∉ edges Q := by
  intro h
  obtain ⟨s,j,hj⟩ := (mem_edges Q _).mp h
  obtain ⟨same,num⟩ := unique Q s r j.isLt.le le_rfl hj
  subst s
  exact j.isLt.ne num

omit [NeZero n] in
lemma start_gap (r : R) : Q.start r-1 ∉ edges Q := by
  intro h
  obtain ⟨s,j,hj⟩ := (mem_edges Q _).mp h
  have eq : point Q s (j.val+1) = point Q r 0 := by
    change Q.start s+((j.val+1:ℕ):ZMod n) = Q.start r+(0:ℕ)
    change Q.start s+j.val=Q.start r-1 at hj
    push_cast; linear_combination hj
  have bad := (unique Q s r j.isLt (Nat.zero_le _) eq).2
  omega

omit [NeZero n] in
theorem roots_set : (edges Q).filter (fun x => x-1 ∉ edges Q) = univ.image Q.start := by
  classical
  ext x
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨hx,hprev⟩
    obtain ⟨r,j,hj⟩ := (mem_edges Q _).mp hx
    refine ⟨r,?_⟩
    cases hv : j.val with
    | zero => simpa [point,hv] using hj
    | succ k =>
      exfalso
      apply hprev
      have eq : x-1=point Q r k := by rw [←hj,hv]; simp [point,Nat.cast_succ,←add_assoc]
      rw [eq]
      exact inside Q r (by have := j.isLt; omega)
  · rintro ⟨r,rfl⟩
    exact ⟨by simpa [point] using inside Q r (Q.positive r), start_gap Q r⟩

noncomputable def marking (gap : ZMod n) (hg : gap∉edges Q) : Marked n := ⟨edges Q,gap,hg⟩

noncomputable def rootEquiv (gap : ZMod n) (hg : gap ∉ edges Q) : R ≃ ↥(roots (marking Q gap hg)) := by
  classical
  have eq : roots (marking Q gap hg) = univ.image Q.start := roots_set Q
  let embed (r : R) : ↥(roots (marking Q gap hg)) :=
    ⟨Q.start r, by rw [eq]; exact mem_image.mpr ⟨r,mem_univ _,rfl⟩⟩
  refine Equiv.ofBijective embed ⟨fun _ _ h => start_injective Q (congrArg Subtype.val h),?_⟩
  intro x
  have hx : x.val ∈ univ.image Q.start := (congrArg (fun S : Finset (ZMod n) => x.val ∈ S) eq).mp x.property
  obtain ⟨r,_,hr⟩ := mem_image.mp hx
  exact ⟨r,Subtype.ext hr⟩

@[simp] lemma rootEquiv_val (gap : ZMod n) (hg : gap ∉ edges Q) (r : R) :
    (rootEquiv Q gap hg r).val=Q.start r := rfl

omit [NeZero n] in
theorem touched_index (gap : ZMod n) (hg : gap ∉ edges Q) {x : ZMod n}
    (hx : x∈touched (marking Q gap hg)) : ∃ r : R, ∃ j : Fin (Q.length r+1), point Q r j.val=x := by
  rcases mem_union.mp hx with he|he
  · obtain ⟨r,j,h⟩ := (mem_edges Q _).mp he
    exact ⟨r,j.castSucc,h⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨r,j,h⟩ := (mem_edges Q _).mp hy
    exact ⟨r,j.succ,by simp only [Fin.val_succ,point,Nat.cast_succ,←add_assoc] at *; rw [h]⟩

lemma recovered_length (gap : ZMod n) (hg : gap∉edges Q) (r : R) :
    length (marking Q gap hg) (Q.start r) = Q.length r := by
  apply le_antisymm
  · by_contra! h
    exact terminal Q r (before_end (marking Q gap hg) (Q.start r) h)
  · by_contra! h
    exact ending (marking Q gap hg) (Q.start r) (inside Q r h)

end SeatingRodGeometry
end

section

open Finset SeatingPlacement SeatingRunCoordinates SeatingRods

namespace SeatingPlacement

@[simp] lemma mem_matched {n : ℕ} [NeZero n] {D W : Type*} [Fintype D] [Fintype W]
    (P : Pattern D W) (f : W → ZMod n) (p : Equiv.Perm (ZMod n)) :
    (f,p) ∈ matched P ↔ Valid P f ∧ ∀ i, p (place f (P.domain i)) = place f (P.image i) := by
  classical
  simp [matched,placements]

end SeatingPlacement

namespace SeatingCanonicalProfile

variable {n : ℕ} [NeZero n] {F R : Type*} [Fintype F] [Fintype R]

variable (G : Marked n) (p : Equiv.Perm (ZMod n)) (f : F → ZMod n) (b : R ≃ ↥(roots G))

noncomputable def widths (i : R) := length G (b i).val
noncomputable def signs (i : R) := positive p (b i).val
noncomputable def coords : Coord F R → ZMod n
  | .inl i => f i
  | .inr ⟨r,false⟩ => (b r).val
  | .inr ⟨r,true⟩ => imageStart G p (b r)

noncomputable abbrev P := pattern F (widths G b) (signs G p b)

private lemma dom_injective (hf : Function.Injective f) (outside : ∀ i, f i ∉ touched G) :
    Function.Injective (fun i => place (coords G p f b) ((P G p b).domain i)) := by
  rintro (i|⟨r,j⟩) (k|⟨s,l⟩) eq
  · apply congrArg Sum.inl; apply hf
    simpa [P,pattern,domain,coords,place] using eq
  · have h : f i = (b s).val + l.val := by simpa [P,pattern,domain,coords,place] using eq
    exact False.elim (outside i (h ▸ index_touched G (b s) l.val (Nat.le_of_lt_succ l.isLt)))
  · have h : f k = (b r).val + j.val := by simpa [P,pattern,domain,coords,place] using eq.symm
    exact False.elim (outside k (h ▸ index_touched G (b r) j.val (Nat.le_of_lt_succ j.isLt)))
  · have h : (b r).val+j.val=(b s).val+l.val := by simpa [P,pattern,domain,coords,place] using eq
    obtain ⟨root,idx⟩ := indices_unique G (b r) (b s) j.val l.val (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ l.isLt) h
    have rs := b.injective root
    subst s
    have jl : j=l := Fin.ext idx
    subst l; rfl

private lemma matching (hn : 2 < n) (hp : Preserves G p) (fixed : ∀ i, p (f i)=f i)
    (i : Index F R (widths G b)) : p (place (coords G p f b) ((P G p b).domain i)) =
      place (coords G p f b) ((P G p b).image i) := by
  obtain i|⟨r,j⟩ := i
  · simp [P,pattern,domain,imagePt,coords,place,fixed]
  · have h := image_coordinates G hn p hp (b r) j
    cases hb : positive p (b r).val <;> simpa [P,pattern,domain,imagePt,coords,place,widths,signs,hb] using h

/-- Every circular edge marking with all incident vertices moved, together with an ordered
selection of its other fixed vertices, gives an actual labelled interval profile. -/
theorem canonical (hn : 2 < n) (hp : Preserves G p) (hf : Function.Injective f)
    (fixed : ∀ i, p (f i)=f i) (outside : ∀ i, f i ∉ touched G)
    (moves : ∀ x ∈ touched G, p x ≠ x) : (coords G p f b,p) ∈ matched (P G p b) := by
  classical
  have eq := matching G p f b hn hp fixed
  have inj := dom_injective G p f b hf outside
  have ok : Valid (P G p b) (coords G p f b) := by
    refine ⟨inj,fun {i j} e => inj (p.injective ((eq i).trans (e.trans (eq j).symm))),?_⟩
    rintro (i|⟨r,j⟩) hi
    · simp [P,pattern] at hi
    · rw [←eq]
      apply Ne.symm
      apply moves
      simpa [P,pattern,domain,coords,place] using index_touched G (b r) j.val (Nat.le_of_lt_succ j.isLt)
  exact (mem_matched ..).mpr ⟨ok,eq⟩

omit [Fintype R] in
theorem canonical_lengths_pos (r : R) : 0 < widths G b r :=
  length_pos G (mem_filter.mp (b r).property).1

theorem canonical_lengths_sum : (∑ r, widths G b r) = G.edges.card := by
  unfold widths
  rw [←marked_sum G]
  exact b.sum_comp (fun x => length G x.val)

end SeatingCanonicalProfile
end

section

open Finset SeatingPlacement SeatingRods SeatingRunCoordinates SeatingRodGeometry

namespace SeatingDecodeProfile

variable {F R : Type*} [Fintype F] [Fintype R] {n : ℕ} [NeZero n]
variable (w : R → ℕ) (s : R → Bool) (f : Coord F R → ZMod n) (p : Equiv.Perm (ZMod n))
variable (hw : ∀ r, 0<w r) (data : (f,p) ∈ matched (pattern F w s))

noncomputable def layout : Layout R n where
  length := w
  positive := hw
  start := fun r => f (.inr (r,false))
  disjoint := by
    have inj := ((mem_matched ..).mp data).1.1
    rintro ⟨r,j⟩ ⟨q,k⟩ h
    have eq : place f ((pattern F w s).domain (.inr ⟨r,j⟩)) =
        place f ((pattern F w s).domain (.inr ⟨q,k⟩)) := by simpa [place,pattern,domain] using h
    exact Sum.inr.inj (inj eq)

include data in
theorem fixed (i : F) : p (f (.inl i))=f (.inl i) := by
  simpa [pattern,place,domain,imagePt] using ((mem_matched ..).mp data).2 (.inl i)

include data in
theorem fixed_injective : Function.Injective (fun i : F => f (.inl i)) := by
  intro i j h
  have inj := ((mem_matched ..).mp data).1.1
  apply Sum.inl.inj (inj (a₁ := Sum.inl i) (a₂ := Sum.inl j) ?_)
  simpa [place,pattern,domain] using h

include data in
theorem at_index (r : R) (i : ℕ) (h : i ≤ w r) :
    p (f (.inr (r,false))+(i:ZMod n)) = f (.inr (r,true)) +
      (if s r then (i:ZMod n) else (w r:ZMod n)-i) := by
  have eq := ((mem_matched ..).mp data).2 (.inr ⟨r,⟨i,by omega⟩⟩)
  cases hs : s r <;> simpa [pattern,place,domain,imagePt,hs] using eq

include data in
theorem changes (r : R) (i : ℕ) (h : i ≤ w r) :
    p (f (.inr (r,false))+(i:ZMod n)) ≠ f (.inr (r,false))+i := by
  let j : Index F R w := .inr ⟨r,⟨i,by omega⟩⟩
  have moves := ((mem_matched ..).mp data).1.2.2 j (by simp [j,pattern])
  have eq := ((mem_matched ..).mp data).2 j
  have ne : p (place f ((pattern F w s).domain j)) ≠ place f ((pattern F w s).domain j) :=
    fun h0 => moves (h0.symm.trans eq)
  simpa [j,pattern,place,domain] using ne

include data in
theorem free_of_fixed (i : F) (r : R) (j : ℕ) (hj : j ≤ w r) :
    f (.inl i) ≠ f (.inr (r,false))+(j:ZMod n) := by
  intro h
  have eq : place f ((pattern F w s).domain (.inl i)) =
      place f ((pattern F w s).domain (.inr ⟨r,⟨j,by omega⟩⟩)) := by
    simpa [pattern,place,domain] using h
  have impossible := ((mem_matched ..).mp data).1.1 eq
  cases impossible

include data in
theorem along_edge (r : R) (i : ℕ) (hi : i<w r) :
    p (f (.inr (r,false))+(i:ZMod n)+1) =
      if s r then p (f (.inr (r,false))+(i:ZMod n))+1 else p (f (.inr (r,false))+(i:ZMod n))-1 := by
  have left := at_index w s f p data r (i+1) hi
  have right := at_index w s f p data r i hi.le
  cases hs : s r <;> simp [hs,Nat.cast_succ,←add_assoc] at left right ⊢ <;> rw [left,right] <;> abel


theorem preserves (gap : ZMod n) (hg : gap∉edges (layout w s f p hw data)) : Preserves (marking (layout w s f p hw data) gap hg) p := by
  intro x hx
  obtain ⟨r,j,hr⟩ := (mem_edges (layout w s f p hw data) _).mp hx
  subst x
  have h := along_edge w s f p data r j.val j.isLt
  cases hs : s r <;> simp [hs] at h
  · exact Or.inr h
  · exact Or.inl h

theorem moves_touched (gap : ZMod n) (hg : gap∉edges (layout w s f p hw data)) {x : ZMod n}
    (hx : x∈touched (marking (layout w s f p hw data) gap hg)) : p x ≠ x := by
  obtain ⟨r,j,rfl⟩ := touched_index (layout w s f p hw data) gap hg hx
  exact changes w s f p data r j.val (Nat.le_of_lt_succ j.isLt)

theorem fixed_outside (gap : ZMod n) (hg : gap∉edges (layout w s f p hw data)) (i : F) :
    f (.inl i) ∉ touched (marking (layout w s f p hw data) gap hg) := by
  intro e
  obtain ⟨r,j,h⟩ := touched_index (layout w s f p hw data) gap hg e
  exact free_of_fixed w s f p data i r j.val (Nat.le_of_lt_succ j.isLt) h.symm

theorem recover_sign (hn : 2<n) (r : R) :
    positive p (((layout w s f p hw data)).start r) = s r := by
  have h := along_edge w s f p data r 0 (hw r)
  cases hs : s r
  · simp only [hs, Bool.false_eq_true,ite_false,Nat.cast_zero,add_zero] at h
    have ne : p (((layout w s f p hw data)).start r+1) ≠ p (((layout w s f p hw data)).start r)+1 := by
      intro e
      change p (f (.inr (r,false))+1)=p (f (.inr (r,false)))+1 at e
      have bad : (2:ZMod n)=0 := by linear_combination h - e
      have dv : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast bad)
      exact (Nat.le_of_dvd (by decide : 0<2) dv).not_gt hn
    simp [positive,ne]
  · simp only [hs,ite_true,Nat.cast_zero,add_zero] at h
    change decide (p (f (.inr (r,false))+1)=p (f (.inr (r,false)))+1)=true
    simp [h]

theorem recover_image (hn : 2<n) (gap : ZMod n) (hg : gap∉edges (layout w s f p hw data)) (r : R) :
    imageStart (marking (layout w s f p hw data) gap hg) p (rootEquiv (layout w s f p hw data) gap hg r) = f (.inr (r,true)) := by
  rw [imageStart,rootEquiv_val,recover_sign w s f p hw data hn,recovered_length]
  have lo := at_index w s f p data r 0 (Nat.zero_le _)
  have hi := at_index w s f p data r (w r) le_rfl
  cases hs : s r
  · simpa [hs,layout] using hi
  · simpa [hs,layout] using lo

end SeatingDecodeProfile
end

section

open Finset SeatingPlacement SeatingRods SeatingRunCoordinates

namespace SeatingTagged

variable {F R : Type*} {n k : ℕ} [NeZero n] [Fintype F] [Fintype R]

structure Code (F R : Type*) (n : ℕ) where
  widths : R → ℕ
  signs : R → Bool
  positions : Coord F R → ZMod n
  perm : Equiv.Perm (ZMod n)

theorem Code.eq_fields {x y : Code F R n} :
    x.widths = y.widths → x.signs = y.signs → x.positions = y.positions → x.perm = y.perm → x=y := by
  cases x; cases y; simp_all

structure GoodCode (c : Code F R n) (k : ℕ) : Prop where
  pos : ∀ r, 0<c.widths r
  sum : ∑ r, c.widths r = k
  matchPerm : (c.positions,c.perm) ∈ matched (pattern F c.widths c.signs)

structure Record (F R : Type*) (n : ℕ) where
  edges : Finset (ZMod n)
  roots : R → ZMod n
  fixed : F → ZMod n
  perm : Equiv.Perm (ZMod n)

theorem Record.eq_fields {x y : Record F R n} :
    x.edges = y.edges → x.roots = y.roots → x.fixed = y.fixed → x.perm = y.perm → x=y := by
  cases x; cases y; simp_all

structure GoodRecord (d : Record F R n) (k : ℕ) : Prop where
  card : d.edges.card=k
  root_inj : Function.Injective d.roots
  root_image : univ.image d.roots = d.edges.filter (fun x => x-1∉d.edges)
  fixed_inj : Function.Injective d.fixed
  fixed_points : ∀ i, d.perm (d.fixed i)=d.fixed i
  outside : ∀ i, d.fixed i ∉ d.edges ∪ d.edges.image (fun x => x+1)
  moves : ∀ x∈d.edges ∪ d.edges.image (fun z => z+1), d.perm x ≠ x
  preserves : ∀ x∈d.edges, d.perm (x+1)=d.perm x+1 ∨ d.perm (x+1)=d.perm x-1

abbrev Codes (F R : Type*) [Fintype F] [Fintype R] (n k : ℕ) [NeZero n] :=
  {c : Code F R n // GoodCode c k}
abbrev Records (F R : Type*) [Fintype F] [Fintype R] (n k : ℕ) [NeZero n] :=
  {d : Record F R n // GoodRecord d k}

noncomputable def graph (E : Finset (ZMod n)) (h : E.card<n) : Marked n := by
  have small : E ≠ univ := by
    rintro rfl
    simp [ZMod.card] at h
  have missing : ∃ x, x ∉ E := by simpa [Finset.eq_univ_iff_forall] using small
  exact ⟨E,missing.choose,missing.choose_spec⟩

variable (c : Codes F R n k) (d : Records F R n k) (hk : k<n)

noncomputable abbrev lay :=
  SeatingDecodeProfile.layout c.val.widths c.val.signs c.val.positions c.val.perm c.property.pos c.property.matchPerm

lemma edge_count : (SeatingRodGeometry.edges (lay c)).card=k :=
  (SeatingRodGeometry.cardinal (lay c)).trans c.property.sum

noncomputable def toRecord : Records F R n k := by
  let Q := lay c
  let G := graph (SeatingRodGeometry.edges Q) ((edge_count c).trans_lt hk)
  let result : Record F R n := ⟨G.edges,Q.start,fun i => c.val.positions (.inl i),c.val.perm⟩
  let w := c.val.widths
  let s := c.val.signs
  let f := c.val.positions
  let p := c.val.perm
  have hw := c.property.pos
  have hm := c.property.matchPerm
  exact ⟨result,
    ⟨edge_count c,SeatingRodGeometry.start_injective Q,(SeatingRodGeometry.roots_set Q).symm,
     SeatingDecodeProfile.fixed_injective w s f p hm,SeatingDecodeProfile.fixed w s f p hm,
     SeatingDecodeProfile.fixed_outside w s f p hw hm G.gap G.free,
     fun _ hx => SeatingDecodeProfile.moves_touched w s f p hw hm G.gap G.free hx,
     SeatingDecodeProfile.preserves w s f p hw hm G.gap G.free⟩⟩

noncomputable abbrev marked := graph d.val.edges (d.property.card.trans_lt hk)

noncomputable def labels : R ≃ ↥(roots (marked d hk)) := by
  let embed (r : R) : ↥(roots (marked d hk)) :=
    ⟨d.val.roots r, (congrArg (fun S : Finset (ZMod n) => d.val.roots r ∈ S)
      d.property.root_image).mp (mem_image.mpr ⟨r,mem_univ _,rfl⟩)⟩
  refine Equiv.ofBijective embed ⟨fun _ _ h => d.property.root_inj (congrArg Subtype.val h),?_⟩
  intro x
  have h : x.val ∈ univ.image d.val.roots :=
    (congrArg (fun S : Finset (ZMod n) => x.val ∈ S) d.property.root_image).mpr x.property
  obtain ⟨r,_,eq⟩ := mem_image.mp h
  exact ⟨r,Subtype.ext eq⟩

@[simp] lemma labels_apply (r : R) : (labels d hk r).val=d.val.roots r := rfl

noncomputable def fromRecord (hn : 2<n) : Codes F R n k := by
  let G := marked d hk
  let b := labels d hk
  let p := d.val.perm
  let f := d.val.fixed
  let c : Code F R n := ⟨SeatingCanonicalProfile.widths G b,SeatingCanonicalProfile.signs G p b,
    SeatingCanonicalProfile.coords G p f b,p⟩
  exact ⟨c,⟨SeatingCanonicalProfile.canonical_lengths_pos G b,
    (SeatingCanonicalProfile.canonical_lengths_sum G b).trans d.property.card,
    SeatingCanonicalProfile.canonical G p f b hn d.property.preserves d.property.fixed_inj
      d.property.fixed_points d.property.outside d.property.moves⟩⟩

end SeatingTagged
end

section

open Finset SeatingPlacement SeatingRods SeatingRunCoordinates SeatingRodGeometry

namespace SeatingTagged

variable {F R : Type*} {n k : ℕ} [NeZero n] [Fintype F] [Fintype R]

theorem record_then_profile (hn : 2<n) (hk : k<n) (c : Codes F R n k) :
    fromRecord (toRecord c hk) hk hn = c := by
  let d := toRecord c hk
  let G := marked d hk
  let Q := lay c
  have hg : G.gap ∉ edges Q := G.free
  apply Subtype.ext
  apply Code.eq_fields
  · funext r
    change length G (Q.start r)=c.val.widths r
    exact recovered_length Q G.gap hg r
  · funext r
    change positive c.val.perm (Q.start r)=c.val.signs r
    exact SeatingDecodeProfile.recover_sign c.val.widths c.val.signs c.val.positions c.val.perm
      c.property.pos c.property.matchPerm hn r
  · funext v
    obtain i|⟨r,orientation⟩ := v
    · rfl
    · cases orientation
      · rfl
      · change imageStart G c.val.perm (labels d hk r)=c.val.positions (.inr (r,true))
        have e : (labels d hk r : ↥(roots G)) = rootEquiv Q G.gap hg r := Subtype.ext rfl
        rw [e]
        exact SeatingDecodeProfile.recover_image c.val.widths c.val.signs c.val.positions c.val.perm
          c.property.pos c.property.matchPerm hn G.gap hg r
  · rfl

theorem profile_then_record (hn : 2<n) (hk : k<n) (d : Records F R n k) :
    toRecord (fromRecord d hk hn) hk = d := by
  let c := fromRecord d hk hn
  let G := marked d hk
  let b := labels d hk
  apply Subtype.ext
  apply Record.eq_fields
  · change edges (lay c)=d.val.edges
    ext x
    rw [mem_edges]
    constructor
    · rintro ⟨r,j,h⟩
      change (b r).val+j.val=x at h
      rw [←h]
      exact before_end G (b r).val j.isLt
    · intro he
      obtain ⟨r,j,coordinate⟩ := cover_edge G he
      obtain ⟨i,rfl⟩ := b.surjective r
      exact ⟨i,j,coordinate⟩
  · rfl
  · rfl
  · rfl

/-- Ordered circular runs, their orientations, and selected fixed positions give a bijection
with actual labelled partial events for permutations. Every record has a unique encoding. -/
noncomputable def bijection (hn : 2<n) (hk : k<n) : Codes F R n k ≃ Records F R n k where
  toFun c := toRecord c hk
  invFun d := fromRecord d hk hn
  left_inv := record_then_profile hn hk
  right_inv := profile_then_record hn hk

end SeatingTagged
end

end

section


section

open Finset SeatingRods SeatingPlacement SeatingTagged

namespace SeatingTagged

variable {F R : Type*} [Fintype F] [Fintype R] {n k : ℕ} [NeZero n]

noncomputable def allowed (R : Type*) [Fintype R] (k : ℕ) : Finset (R → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : R => Icc 1 k)).filter (fun w => ∑ r, w r = k)

theorem allowed_iff (w : R → ℕ) : w ∈ allowed R k ↔ (∀ r, 0<w r) ∧ ∑ r, w r=k := by
  classical
  simp only [allowed,mem_filter,Fintype.mem_piFinset,mem_Icc]
  constructor
  · rintro ⟨hr,e⟩; exact ⟨fun r => (hr r).1,e⟩
  · rintro ⟨h,e⟩
    exact ⟨fun r => ⟨h r,(single_le_sum (fun i _ => Nat.zero_le (w i)) (mem_univ r)).trans e.le⟩,e⟩

noncomputable def widthEquiv :
    Codes F R n k ≃ (w : ↥(allowed R k)) × (s : R → Bool) × ↥(matched (n:=n) (pattern F w.val s)) where
  toFun c := ⟨⟨c.val.widths,(allowed_iff _).mpr ⟨c.property.pos,c.property.sum⟩⟩,
    c.val.signs,⟨(c.val.positions,c.val.perm),c.property.matchPerm⟩⟩
  invFun
    | ⟨w,s,z⟩ => ⟨⟨w.val,s,z.val.1,z.val.2⟩,⟨((allowed_iff _).mp w.property).1,
      ((allowed_iff _).mp w.property).2,z.property⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun ⟨_,_,_⟩ => rfl

open scoped Classical in
theorem profiles_card : Nat.card (Codes F R n k) =
    ∑ w ∈ allowed R k, ∑ s : R → Bool, (matched (n:=n) (pattern F w s)).card := by
  classical
  rw [Nat.card_congr (widthEquiv (F:=F) (R:=R) (n:=n) (k:=k))]
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_attach (allowed R k) (fun w => ∑ s : R → Bool, (matched (n:=n) (pattern F w s)).card)

open scoped Classical in
theorem records_card (hn : 2<n) (hk : k<n) : Nat.card (Records F R n k) =
    ∑ w ∈ allowed R k, ∑ s : R → Bool, (matched (n:=n) (pattern F w s)).card := by
  rw [←Nat.card_congr (bijection (F:=F) (R:=R) hn hk),profiles_card]

end SeatingTagged
end

section

open Finset SeatingPlacement

namespace SeatingTagged

variable {F R : Type*} [Fintype F] [Fintype R] {n k : ℕ} [NeZero n]

def incident (E : Finset (ZMod n)) := E ∪ E.image (fun x => x+1)
def starts (E : Finset (ZMod n)) := E.filter (fun x => x-1∉E)
abbrev EdgePair (n : ℕ) := Finset (ZMod n) × Equiv.Perm (ZMod n)

noncomputable def possible (n k : ℕ) [NeZero n] : Finset (EdgePair n) := by
  classical
  exact univ.filter (fun z => z.1.card=k ∧
    (∀ x∈incident z.1, z.2 x ≠ x) ∧ (∀ x∈z.1, z.2 (x+1)=z.2 x+1 ∨ z.2 (x+1)=z.2 x-1))

noncomputable def available (q : EdgePair n) : Finset (ZMod n) := by
  classical exact univ.filter (fun x => x ∉ incident q.1 ∧ q.2 x=x)

@[simp] lemma mem_possible (z : EdgePair n) : z∈possible n k ↔ z.1.card=k ∧
    (∀ x∈incident z.1, z.2 x ≠ x) ∧ (∀ x∈z.1, z.2 (x+1)=z.2 x+1 ∨ z.2 (x+1)=z.2 x-1) := by
  classical simp [possible]
@[simp] lemma mem_available (q : EdgePair n) (x : ZMod n) :
    x∈available q ↔ x ∉ incident q.1 ∧ q.2 x=x := by
  classical simp [available]

private noncomputable def labelRoots (d : Records F R n k) : R ≃ ↥(starts d.val.edges) := by
  let y : R → ↥(starts d.val.edges) := fun r => ⟨d.val.roots r,
    (congrArg (fun S : Finset (ZMod n) => d.val.roots r ∈ S) d.property.root_image).mp
      (mem_image.mpr ⟨r,mem_univ _,rfl⟩)⟩
  refine Equiv.ofBijective y ⟨fun _ _ e => d.property.root_inj (congrArg Subtype.val e),?_⟩
  intro x
  have hx : x.val∈univ.image d.val.roots :=
    (congrArg (fun S : Finset (ZMod n) => x.val∈S) d.property.root_image).mpr x.property
  obtain ⟨r,_,eq⟩ := mem_image.mp hx
  exact ⟨r,Subtype.ext eq⟩

private noncomputable def labelFixed (d : Records F R n k) : F ↪ ↥(available (d.val.edges,d.val.perm)) where
  toFun i := ⟨d.val.fixed i, (mem_available ..).mpr ⟨d.property.outside _,d.property.fixed_points _⟩⟩
  inj' _ _ eq := d.property.fixed_inj (congrArg Subtype.val eq)

private theorem image_of_equiv {I K : Type*} [Fintype I] [DecidableEq K] (Y : Finset K) (e : I ≃ ↥Y) :
    univ.image (fun i => (e i).val)=Y := by
  ext x
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact (e i).property
  · intro hx; exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- After fixing the underlying permutation and its selected edges, runs can be labelled by
any bijection and the extra fixed vertices by any injection into the eligible diagonals. -/
noncomputable def multiplicities : Records F R n k ≃ (q : ↥(possible n k)) ×
    ((R ≃ ↥(starts q.val.1)) × (F ↪ ↥(available q.val))) where
  toFun d := ⟨⟨(d.val.edges,d.val.perm),(mem_possible ..).mpr
      ⟨d.property.card,d.property.moves,d.property.preserves⟩⟩,labelRoots d,labelFixed d⟩
  invFun
    | ⟨q,b,f⟩ => ⟨⟨q.val.1,fun r => (b r).val,fun i => (f i).val,q.val.2⟩,
        ⟨((mem_possible ..).mp q.property).1,Subtype.val_injective.comp b.injective,
         image_of_equiv _ b,Subtype.val_injective.comp f.injective,
         fun i => ((mem_available ..).mp (f i).property).2,
         fun i => ((mem_available ..).mp (f i).property).1,
         ((mem_possible ..).mp q.property).2.1,((mem_possible ..).mp q.property).2.2⟩⟩
  left_inv d := rfl
  right_inv := fun ⟨⟨⟨E,p⟩,h⟩,b,f⟩ => by
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    apply Prod.ext
    · apply Equiv.ext; intro i; exact Subtype.ext rfl
    · apply Function.Embedding.ext; intro i; exact Subtype.ext rfl

theorem label_count {I K : Type*} [Fintype I] [Fintype K] :
    Nat.card (I ≃ K) = if Fintype.card K=Fintype.card I then (Fintype.card I).factorial else 0 := by
  classical
  split
  · rename_i h
    let e := Fintype.equivOfCardEq h.symm
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl I) e.symm),Nat.card_eq_fintype_card,Fintype.card_perm]
  · rename_i h
    have : IsEmpty (I ≃ K) := ⟨fun e => h (Fintype.card_congr e).symm⟩
    exact Nat.card_of_isEmpty

theorem records_moment :
    Nat.card (Records F R n k) =
    ∑ q ∈ possible n k, (if (starts q.1).card=Fintype.card R then (Fintype.card R).factorial else 0) *
      ((available q).card.choose (Fintype.card F) * (Fintype.card F).factorial) := by
  classical
  rw [Nat.card_congr (multiplicities (F:=F) (R:=R) (n:=n) (k:=k)),Nat.card_sigma]
  simp only [Nat.card_prod,label_count,Fintype.card_coe]
  have emb (q : EdgePair n) : Nat.card (F ↪ ↥(available q)) =
      (available q).card.choose (Fintype.card F)*(Fintype.card F).factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_coe,Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
  simp_rw [emb]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach (possible n k) (fun q => (if (starts q.1).card=Fintype.card R then
    (Fintype.card R).factorial else 0) * ((available q).card.choose (Fintype.card F) * (Fintype.card F).factorial))

end SeatingTagged
end

section

open Finset SeatingPlacement SeatingRods

open scoped Classical

namespace SeatingTagged

variable {n : ℕ} [NeZero n]

noncomputable def mixed (n k r : ℕ) [NeZero n] : ℕ :=
  ∑ q ∈ possible n k, (available q).card.choose r

noncomputable def layer (n k r c : ℕ) [NeZero n] : ℕ :=
  ∑ q ∈ possible n k, if (starts q.1).card=c then (available q).card.choose r else 0

lemma starts_bound {k : ℕ} {q : EdgePair n} (hq : q∈possible n k) : (starts q.1).card ≤ k :=
  (Finset.card_filter_le ..).trans ((mem_possible q).mp hq).1.le

theorem mixed_layers (k r : ℕ) : mixed n k r=∑ c ∈ range (k+1), layer n k r c := by
  unfold mixed layer
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  simp [show (starts q.1).card<k+1 by have h := starts_bound hq; omega]

theorem layer_labels (k r c : ℕ) :
    Nat.card (Records (Fin r) (Fin c) n k) = r.factorial*c.factorial*layer n k r c := by
  rw [records_moment,layer,Finset.mul_sum]
  simp only [Fintype.card_fin]
  apply sum_congr rfl
  intro q hq
  by_cases eq : (starts q.1).card=c
  · simp [eq]; ring
  · simp [eq]

noncomputable def genericSum (F R : Type*) [Fintype F] [Fintype R] (n k : ℕ) [NeZero n] : ℕ :=
  ∑ w ∈ allowed R k, ∑ s : R → Bool, (matched (n:=n) (pattern F w s)).card

noncomputable abbrev profileSum (n k r c : ℕ) [NeZero n] := genericSum (Fin r) (Fin c) n k

lemma records_sum (F R : Type*) [Fintype F] [Fintype R] (hn : 2<n) {k : ℕ} (hk : k<n) :
    Nat.card (Records F R n k) = genericSum F R n k := records_card hn hk

theorem exact_weight (hn : 2<n) {k : ℕ} (hk : k<n) (r c : ℕ) :
    r.factorial*c.factorial*layer n k r c = profileSum n k r c :=
  (layer_labels (n:=n) k r c).symm.trans (records_sum (Fin r) (Fin c) hn hk)

/-- The joint factorial moment of marked edges and available fixed positions is an exact
finite sum over lengths and orientations. The two factorials remove precisely the labels. -/
theorem mixed_profiles (hn : 2<n) {k : ℕ} (hk : k<n) (r : ℕ) :
    (mixed n k r : ℝ) = ∑ c ∈ range (k+1), (profileSum n k r c : ℝ) /
      ((r.factorial:ℝ)*c.factorial) := by
  rw [mixed_layers,Nat.cast_sum]
  apply sum_congr rfl
  intro c hc
  rw [←exact_weight hn hk, Nat.cast_mul,Nat.cast_mul]
  field_simp

end SeatingTagged
end

section

open Finset SeatingFixedMoments

namespace SeatingConditionalMoments

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def fiber (V : Finset α) (q : Equiv.Perm α) : Finset (Equiv.Perm α) := by
  classical exact univ.filter fun p => ∀ x∈V, p x=q x

@[simp] lemma mem_fiber (V : Finset α) (q p : Equiv.Perm α) :
    p∈fiber V q ↔ ∀ x∈V, p x=q x := by classical simp [fiber]

lemma fiber_card (V : Finset α) (q : Equiv.Perm α) :
    (fiber V q).card=(Fintype.card α-V.card).factorial := SeatingObservationFibers.agreement V q

private lemma mark_choices (D : Finset α) (r : ℕ) (p : Equiv.Perm α) :
    (fixedIn D p).card.choose r =
      ∑ T∈D.powersetCard r, if ∀ x∈T,p x=x then 1 else 0 := by
  classical
  have eq : (fixedIn D p).powersetCard r = (D.powersetCard r).filter fun T => ∀ x∈T,p x=x := by
    ext T
    simp only [mem_powersetCard,mem_filter,fixedIn]
    constructor
    · rintro ⟨sub,sz⟩
      exact ⟨⟨fun x hx => (mem_filter.mp (sub hx)).1,sz⟩,fun x hx => (mem_filter.mp (sub hx)).2⟩
    · rintro ⟨⟨sub,sz⟩,fixes⟩
      exact ⟨fun x hx => mem_filter.mpr ⟨sub hx,fixes x hx⟩,sz⟩
  rw [←card_powersetCard,eq]
  simp

private lemma joint_card (V : Finset α) (q : Equiv.Perm α) (r : ℕ) (T : Finset α)
    (hT : T∈Vᶜ.powersetCard r) :
    ((fiber V q).filter (fun p => ∀ x∈T,p x=x)).card ≤ (Fintype.card α-V.card-r).factorial := by
  classical
  let A := (fiber V q).filter fun p => ∀ x∈T,p x=x
  change A.card ≤ _
  rcases A.eq_empty_or_nonempty with empty | ⟨b,hb⟩
  · simp [empty]
  · have bV := (mem_fiber ..).mp (mem_filter.mp hb).1
    have bT := (mem_filter.mp hb).2
    have sub : A ⊆ fiber (V∪T) b := by
      intro p hp
      obtain ⟨pV,pT⟩ := mem_filter.mp hp
      apply (mem_fiber ..).mpr
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact ((mem_fiber ..).mp pV x hx).trans (bV x hx).symm
      · exact (pT x hx).trans (bT x hx).symm
    have disj : Disjoint V T := disjoint_left.mpr fun x hxV hxT =>
      (mem_compl.mp ((mem_powersetCard.mp hT).1 hxT)) hxV
    simpa only [fiber_card,card_union_of_disjoint disj,(mem_powersetCard.mp hT).2,Nat.sub_add_eq] using card_le_card sub

/-- Even after prescribing all images on V, the rth factorial moment of fixed points
outside V is at most one. This holds for each individual nonempty fiber. -/
theorem fiber_moment (V : Finset α) (q : Equiv.Perm α) (r : ℕ) :
    (∑ p∈fiber V q,(fixedIn Vᶜ p).card.choose r)*r.factorial ≤ (fiber V q).card := by
  classical
  have bound : (∑ p∈fiber V q,(fixedIn Vᶜ p).card.choose r) ≤
      (Fintype.card α-V.card).choose r*(Fintype.card α-V.card-r).factorial := by
    simp_rw [mark_choices]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ Vᶜ.powersetCard r, (Fintype.card α-V.card-r).factorial := by
        apply sum_le_sum
        intro T hT
        simpa using joint_card V q r T hT
      _ = _ := by simp [card_powersetCard,Finset.card_compl]
  rw [fiber_card]
  apply (Nat.mul_le_mul_right r.factorial bound).trans
  by_cases hr : r≤Fintype.card α-V.card
  · rw [Nat.mul_right_comm, Nat.choose_mul_factorial_mul_factorial hr]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)]

/-- The bound survives conditioning on any event determined by the images on V. -/
theorem observable_moment (V : Finset α) (A : Finset (Equiv.Perm α))
    (closed : ∀ q∈A, ∀ p∈fiber V q, p∈A) (r : ℕ) :
    (∑ p∈A,(fixedIn Vᶜ p).card.choose r)*r.factorial ≤ A.card := by
  classical
  let obs (p : Equiv.Perm α) (x : ↥V) := p x.val
  let G (y : ↥V → α) := A.filter fun p => obs p=y
  have each (y : ↥V → α) : (∑ p∈G y,(fixedIn Vᶜ p).card.choose r)*r.factorial ≤ (G y).card := by
    rcases (G y).eq_empty_or_nonempty with empty | ⟨b,hb⟩
    · simp [empty]
    · obtain ⟨bA,bY⟩ := mem_filter.mp hb
      have eq : G y = fiber V b := by
        ext p
        simp only [G,mem_filter,mem_fiber]
        constructor
        · rintro ⟨_,hy⟩ x hx
          exact congrFun (hy.trans bY.symm) ⟨x,hx⟩
        · intro h
          exact ⟨closed b bA p ((mem_fiber ..).mpr h), (funext (fun x : ↥V => h x.val x.property)).trans bY⟩
      rw [eq]
      exact fiber_moment V b r
  have sumG := sum_fiberwise_of_maps_to (s:=A) (t:=univ) (g:=obs) (fun _ _ => mem_univ _)
    (fun p => (fixedIn Vᶜ p).card.choose r)
  have countG := card_eq_sum_card_fiberwise (s:=A) (t:=univ) (f:=obs) (fun _ _ => mem_univ _)
  rw [←sumG,sum_mul,countG]
  exact sum_le_sum fun y _ => each y

end SeatingConditionalMoments
end

section

open Finset SeatingEdgeEvents OMA.S_oeis_a393831
open scoped Classical

namespace SeatingCircleTransport

variable {n : ℕ} [NeZero n]

abbrev circle (n : ℕ) [NeZero n] := (ZMod.finEquiv n).toEquiv
abbrev transport (n : ℕ) [NeZero n] := (circle n).permCongr

@[simp] theorem circle_next (x : Fin n) : circle n (next x)=circle n x+1 := by
  change ZMod.finEquiv n (next x)=ZMod.finEquiv n x+1
  rw [SeatingEdgeRuns.next_eq_add,map_add,map_one]

@[simp] theorem transport_at (p : Equiv.Perm (Fin n)) (x : Fin n) :
    transport n p (circle n x)=circle n (p x) := by simp [transport]

theorem moves_iff (p : Equiv.Perm (Fin n)) : (∀ x, p x≠x) ↔ (∀ z,transport n p z≠z) := by
  constructor
  · intro h z; obtain ⟨x,rfl⟩ := (circle n).surjective z
    simpa only [transport_at,ne_eq,Equiv.apply_eq_iff_eq] using h x
  · intro h x; simpa only [transport_at,ne_eq,Equiv.apply_eq_iff_eq] using h (circle n x)

noncomputable def goodEdges (p : Equiv.Perm (ZMod n)) := univ.filter fun x =>
  p (x+1)=p x+1 ∨ p (x+1)=p x-1

private theorem smooth (x y : Fin n) (xy : x≠y) : Adjacent x y ↔
    circle n y=circle n x+1 ∨ circle n y=circle n x-1 := by
  rw [show Adjacent x y ↔ next x=y ∨ next y=x by
    constructor
    · intro h; exact h.2.imp Fin.ext Fin.ext
    · intro h; exact ⟨xy,h.imp (congrArg Fin.val) (congrArg Fin.val)⟩]
  have f : next x=y ↔ circle n y=circle n x+1 := by
    rw [←circle_next,Equiv.apply_eq_iff_eq,eq_comm]
  have b : next y=x ↔ circle n y=circle n x-1 := by
    rw [eq_sub_iff_add_eq,←circle_next,Equiv.apply_eq_iff_eq]
  exact or_congr f b

private theorem distinct_next (hn : 2≤n) (x : Fin n) : x≠next x := by
  intro eq
  have d := congrArg Fin.val eq
  change x.val=(x.val+1)%n at d
  by_cases h : x.val+1<n
  · rw [Nat.mod_eq_of_lt h] at d; omega
  · have xl := x.isLt
    rw [show x.val+1=n by omega,Nat.mod_self] at d
    omega

/-- The original catalogue test for an undirected edge and the signed modular step count
agree on every permutation after transporting the labels. -/
theorem bad_transport (hn : 2≤n) (p : Equiv.Perm (Fin n)) : bad p=(goodEdges (transport n p)).card := by
  unfold bad
  apply card_bijective _ (circle n).bijective
  intro x
  simp only [goodEdges,mem_filter,mem_univ,true_and,←circle_next,transport_at]
  simpa only [circle_next] using smooth (p x) (p (next x)) (fun eq => distinct_next hn x (p.injective eq))

/-- The unsigned choice count for each edge degree transfers along the same equivalence. -/
theorem moment_transport (hn : 2≤n) (k : ℕ) :
    (∑ p : Equiv.Perm (ZMod n), ((goodEdges p).card.choose k : ℝ)) =
      ∑ p : Equiv.Perm (Fin n), ((bad p).choose k : ℝ) := by
  symm
  apply Fintype.sum_equiv (transport n)
  intro p
  rw [bad_transport hn]

end SeatingCircleTransport
end

section

open Finset SeatingTagged SeatingFixedMoments SeatingCircleTransport SeatingConditionalMoments
open scoped Classical

namespace SeatingMarkedMoments

variable {n : ℕ} [NeZero n]

noncomputable def valid (E : Finset (ZMod n)) := univ.filter fun p : Equiv.Perm (ZMod n) =>
  (∀ x∈incident E,p x≠x) ∧ (∀ x∈E,p (x+1)=p x+1 ∨ p (x+1)=p x-1)

lemma valid_iff (E : Finset (ZMod n)) (p : Equiv.Perm (ZMod n)) :
    p∈valid E ↔ (∀ x∈incident E,p x≠x) ∧ E⊆goodEdges p := by
  simp only [valid,mem_filter,mem_univ,true_and]
  apply and_congr_right
  intro _
  exact ⟨fun h _ hx => mem_filter.mpr ⟨mem_univ _,h _ hx⟩,fun h _ hx => (mem_filter.mp (h hx)).2⟩

lemma sum_valid {M : Type*} [AddCommMonoid M] (E : Finset (ZMod n)) (f : Equiv.Perm (ZMod n) → M) :
    ∑ p∈valid E, f p = ∑ p, if p∈valid E then f p else 0 := by simp

lemma outside (E : Finset (ZMod n)) (p : Equiv.Perm (ZMod n)) :
    available (E,p)=fixedIn (incident E)ᶜ p := by
  ext x
  simp [available,fixedIn]

/-- Disintegrate the marked pairs by their actual unlabelled edge set. -/
theorem sum_possible {M : Type*} [AddCommMonoid M] (k : ℕ) (f : EdgePair n → M) :
    ∑ q∈possible n k, f q = ∑ E∈(univ : Finset (ZMod n)).powersetCard k, ∑ p∈valid E,f (E,p) := by
  classical
  have fam : (univ : Finset (ZMod n)).powersetCard k = univ.filter (fun E : Finset (ZMod n) => E.card=k) := by
    ext E; simp
  rw [possible,sum_filter,Fintype.sum_prod_type,fam,sum_filter]
  apply sum_congr rfl
  intro E _
  by_cases h : E.card=k
  · simp only [h,true_and,if_true,valid,sum_filter]
  · simp [h]

lemma valid_closed (E : Finset (ZMod n)) : ∀ q∈valid E,∀ p ∈ fiber (incident E) q,p∈valid E := by
  intro q hq p hp
  have qin := (valid_iff E q).mp hq
  have agree := (mem_fiber ..).mp hp
  apply (valid_iff E p).mpr
  refine ⟨fun x hx => (agree x hx).symm ▸ qin.1 x hx,?_⟩
  intro x hx
  have in0 : x∈incident E := mem_union_left _ hx
  have in1 : x+1∈incident E := mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)
  simpa only [goodEdges,mem_filter,mem_univ,true_and,agree _ in0,agree _ in1] using qin.2 hx

/-- An extra set of r marked fixed points costs at least a factor r! in the total count,
even after conditioning on the chosen adjacency events. -/
theorem mixed_bound (k r : ℕ) : mixed n k r*r.factorial ≤ (possible n k).card := by
  classical
  rw [mixed,sum_possible,Finset.card_eq_sum_ones (possible n k),sum_possible,Finset.sum_mul]
  apply sum_le_sum
  intro E _
  simpa [outside] using
    observable_moment (incident E) (valid E) (valid_closed E) r

lemma edge_choices (p : Equiv.Perm (ZMod n)) (k : ℕ) :
    (goodEdges p).card.choose k=∑ E∈(univ : Finset (ZMod n)).powersetCard k, if E⊆goodEdges p then 1 else 0 := by
  have eq : (goodEdges p).powersetCard k = (univ.powersetCard k).filter fun E => E⊆goodEdges p := by
    ext E; simp only [mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  rw [←card_powersetCard,eq]
  simp

lemma possible_bound (k : ℕ) : (possible n k).card ≤ ∑ p : Equiv.Perm (ZMod n), (goodEdges p).card.choose k := by
  rw [Finset.card_eq_sum_ones (possible n k),sum_possible]
  simp_rw [edge_choices]
  rw [sum_comm]
  apply sum_le_sum
  intro E _
  rw [←card_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,((valid_iff E p).mp hp).2⟩

end SeatingMarkedMoments
end

section

open Finset Filter SeatingTagged SeatingCircleTransport SeatingMarkedMoments SeatingEdgeEvents
open scoped Classical Topology

namespace SeatingFixedCutoff

variable {n : ℕ} [NeZero n]

private lemma zero_iff (E : Finset (ZMod n)) (p : Equiv.Perm (ZMod n)) :
    p∈valid E ∧ (available (E,p)).card=0 ↔ E⊆goodEdges p ∧ ∀ x,p x≠x := by
  rw [valid_iff,Finset.card_eq_zero]
  constructor
  · rintro ⟨⟨moves,sub⟩,empty⟩
    refine ⟨sub,fun x hx => ?_⟩
    by_cases inside : x∈incident E
    · exact moves x inside hx
    · have yes := (mem_available (E,p) x).mpr ⟨inside,hx⟩
      simp [empty] at yes
  · rintro ⟨sub,moves⟩
    refine ⟨⟨fun x _ => moves x,sub⟩,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro x hx
    exact moves x ((mem_available (E,p) x).mp hx).2

noncomputable def exactDegree (n k : ℕ) [NeZero n] : ℝ :=
  ∑ q∈possible n k, if (available q).card=0 then 1 else 0

noncomputable def fixedDegree (n k L : ℕ) [NeZero n] : ℝ :=
  ∑ q∈possible n k, trunc (available q).card L

lemma exact_degree (k : ℕ) : exactDegree n k = ∑ p : Equiv.Perm (ZMod n),
    if ∀ x,p x≠x then ((goodEdges p).card.choose k:ℝ) else 0 := by
  rw [exactDegree,sum_possible]
  simp_rw [sum_valid]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [edge_choices,Nat.cast_sum]
  by_cases hp : ∀ x,p x≠x
  · rw [if_pos hp]
    refine sum_congr rfl fun E _ => ?_
    by_cases h : E⊆goodEdges p
    · obtain ⟨valid,empty⟩ := (zero_iff E p).mpr ⟨h,hp⟩
      simp [valid,empty,h]
    · have nv : p∉valid E := fun mem => h ((valid_iff E p).mp mem).2
      simp [nv,h]
  · rw [if_neg hp]
    apply sum_eq_zero
    intro E _
    by_cases v : p∈valid E
    · have ne : (available (E,p)).card≠0 := fun z => hp ((zero_iff E p).mp ⟨v,z⟩).2
      simp [v,ne]
    · simp [v]

lemma exact_sum (hn : 2≤n) (L : ℕ) : SeatingEdgeLimit.approximationAt n L =
    (∑ k∈range (L+1), (-1:ℝ)^k *exactDegree n k) / n.factorial := by
  rw [SeatingEdgeLimit.approximationAt,dif_neg (NeZero.ne n)]
  congr 1
  simp_rw [exact_degree,Finset.mul_sum]
  rw [sum_comm]
  apply Fintype.sum_equiv (transport n)
  intro p
  change (if ∀ x,p x≠x then trunc (bad p) L else 0) = ∑ k ∈ range (L+1),
    (-1:ℝ)^k * (if ∀ z, transport n p z≠z then ((goodEdges (transport n p)).card.choose k : ℝ) else 0)
  by_cases hp : ∀ x,p x≠x
  · rw [if_pos hp]
    simp_rw [if_pos ((moves_iff p).mp hp)]
    rw [bad_transport hn]; rfl
  · rw [if_neg hp]
    have neg : ¬(∀ x,transport n p x≠x) := fun h => hp ((moves_iff p).mpr h)
    simp_rw [if_neg neg]
    simp

theorem degree_error (k L : ℕ) : |exactDegree n k-fixedDegree n k L| * (L+1).factorial ≤ (possible n k).card := by
  unfold exactDegree fixedDegree
  rw [←sum_sub_distrib]
  have est := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q (_ : q∈possible n k) => real_bound (available q).card L))
  have m : (∑ q∈possible n k, ((available q).card.choose (L+1):ℝ))*((L+1).factorial:ℝ) ≤ (possible n k).card := by
    exact_mod_cast mixed_bound (n:=n) k (L+1)
  exact (mul_le_mul_of_nonneg_right est (by positivity)).trans m

noncomputable def doubleAt (n K L : ℕ) : ℝ :=
  if h : n=0 then 0 else
    haveI : NeZero n := ⟨h⟩
    (∑ k∈range (K+1),(-1:ℝ)^k*fixedDegree n k L)/n.factorial

theorem exact_mixed (k L : ℕ) : fixedDegree n k L=∑ r∈range (L+1),(-1:ℝ)^r*(mixed n k r:ℝ) := by
  unfold fixedDegree trunc
  rw [sum_comm]
  simp only [mixed,Nat.cast_sum,mul_sum]

end SeatingFixedCutoff
end

section

open Finset Filter SeatingTagged SeatingMarkedMoments SeatingCircleTransport SeatingFixedCutoff
open scoped Classical Topology

namespace SeatingDoubleLimit

variable {n : ℕ} [NeZero n]

lemma count_bound (hn : 2≤n) (k : ℕ) (room : 4*k≤n) :
    ((possible n k).card:ℝ) ≤ 8^k * n.factorial := by
  have p : ((possible n k).card:ℝ) ≤ ∑ q : Equiv.Perm (ZMod n), ((goodEdges q).card.choose k:ℝ) := by
    exact_mod_cast possible_bound (n:=n) k
  rw [moment_transport hn] at p
  have h := (div_le_iff₀ (by positivity : (0:ℝ)<n.factorial)).mp (SeatingEdgeMoments.moment room)
  apply p.trans (h.trans ?_)
  gcongr
  apply div_le_self (by positivity)
  exact_mod_cast Nat.factorial_pos k

/-- The cost of the second truncation, uniformly over every edge degree retained by the
first truncation. A crude geometric upper bound is enough at this moving cutoff. -/
theorem error (hn : 2≤n) (L : ℕ) (room : 4*L≤n) :
    |SeatingEdgeLimit.approximationAt n L-doubleAt n L L| ≤ (8:ℝ)^L/L.factorial := by
  have pos : (0:ℝ)<n.factorial := by positivity
  have hL : (0:ℝ)<(L+1).factorial := by positivity
  rw [exact_sum hn,doubleAt,dif_neg (NeZero.ne n),←sub_div,abs_div,abs_of_pos pos,←sum_sub_distrib]
  have each (k : ℕ) (hk : k∈range (L+1)) :
      |(-1:ℝ)^k*exactDegree n k-(-1:ℝ)^k*fixedDegree n k L| ≤
        (8:ℝ)^L*n.factorial/(L+1).factorial := by
    have le : k≤L := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,le_div_iff₀ hL]
    apply (degree_error k L).trans ((count_bound hn k (by omega)).trans ?_)
    gcongr
    norm_num
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum each)) pos.le).trans
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have pos1 : (L:ℝ)+1≠0 := by positivity
  have fac : (L.factorial:ℝ)≠0 := by positivity
  apply le_of_eq
  field_simp

open OMA.S_oeis_a393831 SeatingTruncation in
/-- The catalogue probability and the exact signed double sum over marked edges and fixed
points have identical asymptotics to every inverse power of n. -/
theorem negligible (J : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^J*
    |(count n:ℝ)/n.factorial-doubleAt n (cutoff n) (cutoff n)|) atTop (𝓝 0) := by
  have edges := SeatingEdgeLimit.negligible_edges J
  have fixed := SeatingTruncation.negligible J 0 (A:=8) (by norm_num)
  simp only [pow_zero,mul_one] at fixed
  have lim := edges.add fixed
  rw [add_zero] at lim
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ lim
  filter_upwards [eventually_ge_atTop 2,cutoff_atTop.eventually_ge_atTop 4] with n hn hL
  let : NeZero n := ⟨by omega⟩
  let L := cutoff n
  have low : L^8≤n := Nat.pow_nthRoot_le (.inl (by decide : 8 ≠ 0))
  have room : 4*L≤n := calc
    4*L ≤ L*L := Nat.mul_le_mul_right L hL
    _ = L^2 := (pow_two _).symm
    _ ≤ L^8 := Nat.pow_le_pow_right (by change 1≤cutoff n; omega) (by decide)
    _ ≤ n := low
  have tri := abs_sub_le ((count n:ℝ)/n.factorial) (SeatingEdgeLimit.approximationAt n L) (doubleAt n L L)
  calc
    _ ≤ (n:ℝ)^J*(|(count n:ℝ)/n.factorial-SeatingEdgeLimit.approximationAt n L| + (8:ℝ)^L/L.factorial) :=
      mul_le_mul_of_nonneg_left (tri.trans (add_le_add_right (error hn L room) _)) (by positivity)
    _ = _ := by ring

end SeatingDoubleLimit
end

section

open Finset SeatingTagged
open scoped Classical

namespace SeatingWidthCounts

/-- Removing the mandatory first edge from each run leaves a weak composition. -/
noncomputable def excessEquiv (R : Type*) [Fintype R] (d : ℕ) :
    ↥(allowed R (Fintype.card R+d)) ≃ {g : R → ℕ // ∑ i,g i=d} where
  toFun w := ⟨fun i => w.val i-1,by
    obtain ⟨pos,size⟩ := (allowed_iff _).mp w.property
    have eq : ∀ i,w.val i=(w.val i-1)+1 := fun i => by have := pos i; omega
    have sumPlus : (∑ i,(w.val i-1)) + Fintype.card R = ∑ i,w.val i := by
      calc
        _ = ∑ i, ((w.val i-1)+1) := by simp [sum_add_distrib]
        _ = ∑ i,w.val i := sum_congr rfl fun i _ => (eq i).symm
    change (∑ i,(w.val i-1))=d
    omega⟩
  invFun g := ⟨fun i => g.val i+1,(allowed_iff _).mpr ⟨fun i => Nat.succ_pos _,by
    simp [sum_add_distrib,g.property,Nat.add_comm]⟩⟩
  left_inv w := by
    apply Subtype.ext; funext i
    have := ((allowed_iff _).mp w.property).1 i
    exact Nat.sub_add_cancel this
  right_inv g := by apply Subtype.ext; funext i; simp

/-- Exact profile multiplicity for k chosen edges split into c labelled runs, including
the empty family. -/
theorem widths (c k : ℕ) (hc : c≤k) : (allowed (Fin c) k).card=(k-1).choose (k-c) := by
  let d := k-c
  let e := (excessEquiv (Fin c) d).trans (Sym.equivNatSumOfFintype (Fin c) d).symm
  have h := Fintype.card_congr e
  have e2 : c+d=k := by dsimp [d]; omega
  simpa only [Fintype.card_coe,Sym.card_sym_eq_choose,Fintype.card_fin,e2] using h

/-- The factorials and orientations bound each excess layer by a Poisson weight times
k^(2d)/d!, uniformly over every possible number of adjacent marked edges. -/
theorem weighted (c k : ℕ) (hc : c≤k) :
    (allowed (Fin c) k).card * 2^c * k.factorial * (k-c).factorial ≤
      2^k*(k^2)^(k-c)*c.factorial := by
  let d := k-c
  have b1 : (k-1).choose d*d.factorial≤k^d := by
    rw [Nat.mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (by omega) _)
  have b2 : k.factorial≤c.factorial*k^d := by
    have dh : d≤k := by dsimp [d]; omega
    rw [←Nat.factorial_mul_descFactorial dh,show k-d=c by dsimp [d]; omega]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)
  have b3 : 2^c≤2^k := Nat.pow_le_pow_right (by decide) hc
  rw [widths c k hc]
  change (k-1).choose d * 2^c * k.factorial * d.factorial ≤ 2^k*(k^2)^d*c.factorial
  calc
    _ = ((k-1).choose d*d.factorial)*2^c*k.factorial := by ring
    _ ≤ k^d*2^k*(c.factorial*k^d) := by gcongr
    _ = _ := by rw [pow_two,mul_pow]; ring

end SeatingWidthCounts
end

end

section


section

open Finset SeatingPlacement SeatingProfileSeries SeatingRationalProfiles SeatingAffineGraph

namespace SeatingShiftedJets

noncomputable def shifted (d : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ := if d≤j then a (j-d) else 0

lemma partial_shift (d J : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (∑ j∈range J, shifted d a j*x^j) = x^d*∑ g∈range (J-d),a g*x^g := by
  by_cases le : d≤J
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [sum_range_add]
    have early : (∑ j∈range d,shifted d a j*x^j)=0 := by
      apply sum_eq_zero; intro j hj; simp [shifted,not_le.mpr (mem_range.mp hj)]
    rw [early,zero_add,Nat.add_sub_cancel_left,mul_sum]
    apply sum_congr rfl; intro j _
    simp [shifted,pow_add]; ring
  · rw [Nat.sub_eq_zero_of_le (by omega : J≤d),range_zero,sum_empty,mul_zero]
    apply sum_eq_zero; intro j hj
    have h := mem_range.mp hj
    simp [shifted,show ¬d≤j by omega]

/-- Shifting a uniform remainder by x^d keeps a single formula, including d≥J. -/
theorem shift_error {u B x : ℝ} (hx : 0<x) (d J : ℕ) (a : ℕ → ℝ)
    (h : |u/x^d - ∑ g∈range (J-d), a g*x^g| ≤ 2*(B*x)^(J-d)) :
    |u-∑ j∈range J,shifted d a j*x^j| ≤ 2*x^d*(B*x)^(J-d) := by
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hx.le d)
  rw [partial_shift]
  have eq : u-x^d*(∑ g∈range (J-d),a g*x^g) =
      x^d*(u/x^d-∑ g∈range (J-d),a g*x^g) := by field_simp
  rw [eq,abs_mul,abs_of_pos (pow_pos hx _)]
  linarith only [h',show x^d*(2*(B*x)^(J-d))=2*x^d*(B*x)^(J-d) by ring]

/-- Compensation for the growth in the number of run lengths. -/
theorem absorb {K B x : ℝ} (hK : 0≤K) (hKB : K≤B) (hx : 0≤x) (small : K*x≤1) (d J : ℕ) :
    K^d * (x^d*(B*x)^(J-d)) ≤ B^J*x^J := by
  have hB := hK.trans hKB
  by_cases le : d≤J
  · rw [mul_pow]
    calc
      _ = (K^d*B^(J-d))*(x^d*x^(J-d)) := by ring
      _ ≤ (B^d*B^(J-d))*(x^d*x^(J-d)) := by gcongr
      _ = _ := by rw [←pow_add,←pow_add,Nat.add_sub_of_le le]
  · have le' : J≤d := by omega
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le'
    rw [Nat.sub_eq_zero_of_le (by omega : J≤J+b),pow_zero,mul_one,←mul_pow,pow_add]
    have h : (K*x)^b≤1 := pow_le_one₀ (mul_nonneg hK hx) small
    calc
      _ ≤ (K*x)^J*1 := mul_le_mul_of_nonneg_left h (pow_nonneg (mul_nonneg hK hx) _)
      _ ≤ _ := by rw [mul_one,mul_pow]; gcongr

variable {D V : Type*} [Fintype D] [Fintype V] (P : Pattern D V)

theorem jet_bound : Bounded (jet P) (cost P) := by
  classical
  have h := divided_bound (Nat.cast_nonneg (univ : Finset (Event P)).card)
    (normalized_bound (source P) (target P) (offset P) univ) (Fintype.card D)
  intro j
  simpa only [jet,cost,polynomial,Nat.card_eq_fintype_card,card_univ] using h j

end SeatingShiftedJets
end

section

open Finset SeatingTagged SeatingRods SeatingShiftedJets SeatingPlacement
open scoped Classical

namespace SeatingRodEstimates

def size (r k : ℕ) := r+k+1
def major (r k : ℕ) := 16*(size r k)^2

lemma size_pos (r k : ℕ) : 1≤ size r k := Nat.succ_le_succ (Nat.zero_le _)
lemma edge_major (r k : ℕ) : k^2 ≤ major r k := by
  have h : k≤ size r k := by unfold size; omega
  have p := Nat.pow_le_pow_left h 2
  unfold major; omega

lemma room_at_cutoff {r k L n : ℕ} (hr : r≤L) (hk : k≤L) (hL : 4≤L) (hn : L^8≤n) :
    2*major r k≤n := by
  have h : size r k≤3*L := by unfold size; omega
  have p : 288≤L^6 := (show 288≤4^6 by decide).trans (Nat.pow_le_pow_left hL _)
  calc
    2*major r k ≤ 2*(16*(3*L)^2) := by unfold major; gcongr
    _ = 288*L^2 := by ring
    _ ≤ L^6*L^2 := Nat.mul_le_mul_right _ p
    _ = L^8 := (pow_add _ 6 2).symm
    _ ≤ n := hn

lemma major_geometry {r k c : ℕ} (hc : c≤k) :
    r+k+c ≤ major r k ∧ (2*(r+2*c)+1)*k < 2*major r k ∧ 3*(r+k+c)^2+(r+k+c) ≤ major r k := by
  let z := size r k
  have hz : 1≤z := size_pos r k
  have z2 : z≤z^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hz
  have v : r+k+c≤2*z := by dsimp [z,size]; omega
  have u : r+2*c≤2*z := by dsimp [z,size]; omega
  have k0 : k≤z := by dsimp [z,size]; omega
  have p : (2*(r+2*c)+1)*k≤(4*z+1)*z := Nat.mul_le_mul (by omega) k0
  have q := Nat.pow_le_pow_left v 2
  change _ ≤ 16*z^2 ∧ _ < 2*(16*z^2) ∧ _≤16*z^2
  constructor
  · omega
  constructor <;> nlinarith

variable {r k c n : ℕ} [NeZero n]

lemma rod_cost (hc : c≤k) {w : Fin c → ℕ} (hw : w∈allowed (Fin c) k) (s : Fin c → Bool) :
    cost (pattern (Fin r) w s) ≤ (major r k:ℝ) := by
  apply (cost_bound _).trans
  have eq : Fintype.card (Index (Fin r) (Fin c) w) = r+k+c := by
    rw [index_card,((allowed_iff _).mp hw).2,Fintype.card_fin,Fintype.card_fin]
  rw [eq]
  exact_mod_cast (major_geometry (r:=r) hc).2.2

/-- Remove the dimension shift between independent coordinates and prescribed images before
summing different width types. The estimate includes profiles whose first term is beyond J. -/
theorem rod_error (hc : c≤k) (room : 2*major r k≤n) {w : Fin c → ℕ}
    (hw : w∈allowed (Fin c) k) (s : Fin c → Bool) (J : ℕ) :
    let P := pattern (Fin r) w s
    let x := (n:ℝ)⁻¹
    |((matched (n:=n) P).card:ℝ)/n.factorial-∑ j∈range J,shifted (k-c) (jet P) j*x^j| ≤
      2*x^(k-c)*((major r k:ℝ)*x)^(J-(k-c)) := by
  let P := pattern (Fin r) w s
  let d := k-c
  let x := (n:ℝ)⁻¹
  have n0 : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have x0 : 0<x := inv_pos.mpr n0
  have wid := ((allowed_iff _).mp hw).2
  have vi : Fintype.card (Index (Fin r) (Fin c) w)=r+k+c := by rw [index_card,wid,Fintype.card_fin,Fintype.card_fin]
  have ui : Fintype.card (Coord (Fin r) (Fin c))=r+2*c := by rw [coord_card,Fintype.card_fin,Fintype.card_fin]
  have fac := major_geometry (r:=r) hc
  have hv : Fintype.card (Index (Fin r) (Fin c) w) ≤ n := by rw [vi]; omega
  have lift : (2*(Fintype.card (Coord (Fin r) (Fin c)):ℤ)+1)*(k:ℤ)<(n:ℤ) := by
    rw [ui]; exact_mod_cast fac.2.1.trans_le room
  have costB := rod_cost (r:=r) hc hw s
  have small : cost P/n≤1/2 := by
    rw [div_le_div_iff₀ n0 (by norm_num)]
    have h : (2:ℝ)*(major r k:ℝ)≤n := by exact_mod_cast room
    change cost (pattern (Fin r) w s)*2≤1*n
    linarith
  have rem := match_remainder P hv (k:ℤ) (by positivity)
    (fun e => by simpa only [wid] using all_offsets (F:=Fin r) w s e) lift (J-d) small
  have eq : (n:ℝ)^(Fintype.card (Index (Fin r) (Fin c) w))/(n:ℝ)^(Fintype.card (Coord (Fin r) (Fin c))) =
      (x^d)⁻¹ := by
    rw [vi,ui,show r+k+c=(r+2*c)+d by dsimp [d]; omega,pow_add]
    dsimp [x]; rw [inv_pow,inv_inv]; field_simp
  have v := shift_error x0 d J (jet P) (by
    rw [eq,←div_eq_mul_inv,div_eq_mul_inv (cost P) (n:ℝ)] at rem
    exact rem)
  apply v.trans
  have cm : 0≤cost P := SeatingProfileSeries.cost_nonneg (Nat.cast_nonneg _) _
  gcongr

end SeatingRodEstimates
end

section

open Finset SeatingTagged
open scoped Classical

namespace SeatingLayerAverage

abbrev Profile (c : ℕ) := (Fin c → ℕ) × (Fin c → Bool)
noncomputable def family (k c : ℕ) : Finset (Profile c) := (allowed (Fin c) k) ×ˢ univ
noncomputable def avg (r k c : ℕ) (f : Profile c → ℝ) : ℝ :=
  (∑ a∈family k c, f a)/((r.factorial:ℝ)*c.factorial)
noncomputable def weight (r k : ℕ) : ℝ := (2:ℝ)^k/((r.factorial:ℝ)*k.factorial)

lemma weight_pos (r k : ℕ) : 0<weight r k := by unfold weight; positivity

lemma family_card (k c : ℕ) : (family k c).card=(allowed (Fin c) k).card*2^c := by
  simp [family]

lemma count_weight (r k c : ℕ) (le : c≤k) :
    ((family k c).card:ℝ)/((r.factorial:ℝ)*c.factorial) ≤ weight r k * ((k:ℝ)^2)^(k-c) := by
  let d := k-c
  have b := SeatingWidthCounts.weighted c k le
  have one : 1≤d.factorial := Nat.factorial_pos _
  have nat : (family k c).card*k.factorial ≤ 2^k*(k^2)^d*c.factorial := by
    rw [family_card]
    apply (Nat.le_mul_of_pos_right _ one).trans b
  have h : ((family k c).card:ℝ)*k.factorial ≤ (2:ℝ)^k*((k:ℝ)^2)^d*c.factorial := by exact_mod_cast nat
  unfold weight
  field_simp
  dsimp [d] at h
  nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℝ)≤r.factorial by positivity)]

lemma avg_bound (r k c : ℕ) (le : c≤k) (f : Profile c → ℝ) {B : ℝ} (b0 : 0≤B)
    (bound : ∀ a∈family k c, |f a|≤B) : |avg r k c f| ≤ (weight r k * ((k:ℝ)^2)^(k-c))*B := by
  have den : 0<((r.factorial:ℝ)*c.factorial) := by positivity
  unfold avg
  rw [abs_div,abs_of_pos den]
  calc
    _ ≤ (∑ _∈family k c,B)/((r.factorial:ℝ)*c.factorial) :=
      div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum bound)) den.le
    _ = ((family k c).card/((r.factorial:ℝ)*c.factorial))*B := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (count_weight r k c le) b0

lemma avg_sub (r k c : ℕ) (f g : Profile c → ℝ) :
    avg r k c (fun a => f a-g a)=avg r k c f-avg r k c g := by
  simp only [avg,sum_sub_distrib,sub_div]

lemma avg_partial (r k c J : ℕ) (f : Profile c → ℕ → ℝ) (x : ℝ) :
    avg r k c (fun a => ∑ j∈range J, f a j*x^j) =
      ∑ j∈range J, avg r k c (fun a => f a j)*x^j := by
  unfold avg
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl; intro j _
  rw [←sum_mul]; ring

end SeatingLayerAverage
end

section

open Finset SeatingTagged SeatingRods SeatingShiftedJets SeatingPlacement SeatingRodEstimates SeatingLayerAverage
open scoped Classical

namespace SeatingLayerEstimates

noncomputable def atom (r k c : ℕ) (a : Profile c) : ℕ → ℝ := shifted (k-c) (jet (pattern (Fin r) a.1 a.2))
noncomputable def coeff (r k c j : ℕ) := avg r k c (fun a => atom r k c a j)
noncomputable def mass (n r k c : ℕ) [NeZero n] := avg r k c
  (fun a => ((matched (n:=n) (pattern (Fin r) a.1 a.2)).card:ℝ)/n.factorial)

lemma mass_eq (n r k c : ℕ) [NeZero n] : mass n r k c =
    (profileSum n k r c : ℝ)/((r.factorial:ℝ)*c.factorial)/n.factorial := by
  unfold mass avg family profileSum genericSum
  rw [sum_product]
  simp only [Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl; intro w _
  apply sum_congr
  · ext s; simp
  · intro s _; ring

lemma coeff_bound (r k c j : ℕ) (le : c≤k) :
    |coeff r k c j| ≤ weight r k*(major r k:ℝ)^j := by
  let d := k-c
  have B : (0:ℝ)≤ major r k := by positivity
  have K : (k:ℝ)^2≤(major r k:ℝ) := by exact_mod_cast edge_major r k
  by_cases low : d≤j
  · have each (a : Profile c) (ha : a∈family k c) : |atom r k c a j| ≤ (major r k:ℝ)^(j-d) := by
      have hw := (mem_product.mp ha).1
      change |shifted d (jet (pattern (Fin r) a.1 a.2)) j| ≤ _
      rw [shifted,if_pos low]
      apply (jet_bound _ (j-d)).trans
      have c0 : 0≤cost (pattern (Fin r) a.1 a.2) := SeatingProfileSeries.cost_nonneg (Nat.cast_nonneg _) _
      exact pow_le_pow_left₀ c0 (rod_cost le hw _) _
    apply (avg_bound r k c le _ (pow_nonneg B _) each).trans
    calc
      _ ≤ weight r k*(major r k:ℝ)^d*(major r k:ℝ)^(j-d) := by
        change weight r k*((k:ℝ)^2)^d*(major r k:ℝ)^(j-d) ≤ _
        have h := weight_pos r k; gcongr
      _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le low]
  · have h : coeff r k c j=0 := by
      simp [coeff,avg,atom,shifted,show ¬k-c≤j from low]
    rw [h,abs_zero]; exact mul_nonneg (weight_pos ..).le (pow_nonneg B _)

/-- After summing all positive widths and directions at fixed edge, root and singleton
counts, the factorial weights absorb the full excess power in the uniform remainder. -/
theorem layer_error (n r k c J : ℕ) [NeZero n] (le : c≤k) (room : 2*major r k≤n) :
    |mass n r k c-∑ j∈range J,coeff r k c j*(n:ℝ)⁻¹^j| ≤
      2*weight r k*(major r k:ℝ)^J*(n:ℝ)⁻¹^J := by
  let d := k-c
  let x := (n:ℝ)⁻¹
  let B := (major r k:ℝ)
  let K := (k:ℝ)^2
  have B0 : 0≤B := by dsimp [B]; positivity
  have K0 : 0≤K := by dsimp [K]; positivity
  have x0 : 0≤x := by dsimp [x]; positivity
  have KB : K≤B := by dsimp [K,B]; exact_mod_cast edge_major r k
  have Kx : K*x≤1 := by
    change K*(n:ℝ)⁻¹≤1
    rw [←div_eq_mul_inv,div_le_one (by exact_mod_cast NeZero.pos n : (0:ℝ)<n)]
    apply KB.trans
    dsimp [B]; exact_mod_cast (show major r k≤n by omega)
  change |avg r k c _ - ∑ j∈range J, avg r k c (fun a => atom r k c a j)*x^j| ≤ _
  rw [←avg_partial,←avg_sub]
  have bound := avg_bound r k c le _ (show 0≤2*x^d*(B*x)^(J-d) by positivity)
    (fun a ha => rod_error le room (mem_product.mp ha).1 a.2 J)
  apply bound.trans
  have h := absorb K0 KB x0 Kx d J
  calc
    _ = 2*weight r k*(K^d*(x^d*(B*x)^(J-d))) := by dsimp [K,d]; ring
    _ ≤ 2*weight r k*(B^J*x^J) := mul_le_mul_of_nonneg_left h (by have := weight_pos r k; positivity)
    _ = _ := by ring

end SeatingLayerEstimates
end

section

open Finset Filter
open scoped Topology

namespace SeatingFactorialRectangle

noncomputable def term (A : ℝ) (i : ℕ) := A^i/i.factorial
noncomputable def full (A : ℝ) := ∑' i : ℕ,term A i
noncomputable def tail (A : ℝ) (L : ℕ) := ∑' i : ℕ,term A (i+L)
noncomputable def rect (L : ℕ) (f : ℕ → ℕ → ℝ) := ∑ k∈range L, ∑ r∈range L, f k r
noncomputable def total (f : ℕ → ℕ → ℝ) := ∑' k : ℕ, ∑' r : ℕ, f k r

lemma term_nonneg {A : ℝ} (h : 0≤A) (i : ℕ) : 0≤term A i := by unfold term; positivity
lemma term_summable (A : ℝ) : Summable (term A) := Real.summable_pow_div_factorial A
lemma full_nonneg {A : ℝ} (h : 0≤A) : 0≤full A := tsum_nonneg (term_nonneg h)
lemma tail_nonneg {A : ℝ} (h : 0≤A) (L : ℕ) : 0≤tail A L := tsum_nonneg (fun _ => term_nonneg h _)
lemma partial_le_full {A : ℝ} (h : 0≤A) (L : ℕ) : ∑ i∈range L,term A i≤full A :=
  (term_summable A).sum_le_tsum _ (fun i _ => term_nonneg h i)

private theorem one_dim {a : ℕ → ℝ} {A M : ℝ} (bg : ∀ i,|a i|≤M*term A i) (L : ℕ) :
    |(∑' i : ℕ, a i) - ∑ i∈range L,a i| ≤ M*tail A L := by
  have major := (term_summable A).mul_left M
  have sub : Summable a := major.of_norm_bounded (fun i => (Real.norm_eq_abs _).symm ▸ bg i)
  have tailMajor := (summable_nat_add_iff L).mpr major
  have norms := tailMajor.of_nonneg_of_le (fun i => norm_nonneg (a (i+L))) (fun i => by
    rw [Real.norm_eq_abs]; exact bg (i+L))
  have id := sub.sum_add_tsum_nat_add L
  rw [←id,add_sub_cancel_left,←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm norms).trans
  have comp := norms.tsum_le_tsum (fun i => (Real.norm_eq_abs _).symm ▸ bg (i+L)) tailMajor
  simpa only [tail,tsum_mul_left] using comp

lemma full_bound {a : ℕ → ℝ} {A M : ℝ} (bg : ∀ i,|a i|≤M*term A i) : |∑' i : ℕ,a i| ≤ M*full A := by
  simpa [full,tail] using one_dim bg 0

/-- A factorial product bound makes both tails of a square summation region small. -/
theorem rect_tail {A M : ℝ} (hA : 0≤A) (hM : 0≤M) {f : ℕ → ℕ → ℝ}
    (bg : ∀ k r,|f k r|≤M*term A k*term A r) (L : ℕ) :
    |total f-rect L f| ≤ 2*M*full A*tail A L := by
  let rows (k : ℕ) := ∑' r : ℕ, f k r
  have bRow (k : ℕ) : |rows k| ≤ (M*full A)*term A k := by
    calc
      _ ≤ (M*term A k)*full A := full_bound (bg k)
      _ = _ := by ring
  have a := one_dim bRow L
  have b : |(∑ k∈range L,rows k)-rect L f| ≤ (M*tail A L)*full A := by
    rw [rect,←sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k∈range L, M*term A k*tail A L := sum_le_sum fun k _ => one_dim (bg k) L
      _ = (M*tail A L)*∑ k∈range L,term A k := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (partial_le_full hA _) (mul_nonneg hM (tail_nonneg hA _))
  have tri := abs_sub_le (total f) (∑ k∈range L,rows k) (rect L f)
  have bnd := tri.trans (add_le_add a b)
  linarith only [bnd,show (M*full A)*tail A L+(M*tail A L)*full A=2*M*full A*tail A L by ring]

lemma tail_mono {A : ℝ} (hA : 0≤A) (L : ℕ) : tail A (L+1)≤tail A L := by
  have s := (summable_nat_add_iff L).mpr (term_summable A)
  have eq := s.sum_add_tsum_nat_add 1
  have rest : (∑' i : ℕ,term A (i+1+L))=tail A (L+1) := by
    unfold tail; congr 1; funext i; rw [show i+1+L=i+(L+1) by omega]
  change (∑ i∈range 1, term A (i+L))+(∑' i : ℕ, term A (i+1+L))=tail A L at eq
  rw [rest] at eq
  simp only [sum_range_one,zero_add] at eq
  linarith [term_nonneg hA L]

theorem negligible (p : ℕ) {A M : ℝ} (hA : 0≤A) (hM : 0≤M) {f : ℕ → ℕ → ℝ}
    (bg : ∀ k r, |f k r|≤M*term A k*term A r) :
    Tendsto (fun n : ℕ => (n:ℝ)^p * |total f-rect (SeatingTruncation.cutoff n+1) f|) atTop (𝓝 0) := by
  have limit := (SeatingTruncation.negligible_tail p 0 A hA).mul_const (2*M*full A)
  simp only [pow_zero,one_mul,zero_mul] at limit
  apply squeeze_zero (fun _ => by positivity) _ limit
  intro n
  let L := SeatingTruncation.cutoff n
  have c0 : 0≤2*M*full A := by have := full_nonneg hA; positivity
  calc
    _ ≤ (n:ℝ)^p*(2*M*full A*tail A L) := mul_le_mul_of_nonneg_left
      ((rect_tail hA hM bg (L+1)).trans (mul_le_mul_of_nonneg_left (tail_mono hA L) c0)) (by positivity)
    _ = _ := by
      have t : tail A L = ∑' r : ℕ,A^(L+r)/(L+r).factorial := by
        unfold tail term; apply tsum_congr; intro r; rw [Nat.add_comm r]
      rw [t]; change _ = ((n:ℝ)^p*(∑' r : ℕ,A^(L+r)/(L+r).factorial))*(2*M*full A); ring

/-- At a fixed rectangle no infinite-series rearrangement is needed to control the rowwise errors. -/
theorem rect_bound {A M : ℝ} (hA : 0≤A) (hM : 0≤M) (L : ℕ) (f : ℕ → ℕ → ℝ)
    (bg : ∀ k∈range L,∀ r∈range L, |f k r|≤M*term A k*term A r) :
    |rect L f| ≤ M*(full A)^2 := by
  unfold rect
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k∈range L, M*term A k*full A := by
      apply sum_le_sum; intro k hk
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (bg k hk)).trans
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (partial_le_full hA L) (mul_nonneg hM (term_nonneg hA _))
    _ = (M*full A)*(∑ k∈range L,term A k) := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    _ ≤ (M*full A)*full A := mul_le_mul_of_nonneg_left (partial_le_full hA L) (mul_nonneg hM (full_nonneg hA))
    _ = _ := by ring

end SeatingFactorialRectangle
end

section

open Finset SeatingLayerEstimates SeatingLayerAverage SeatingRodEstimates SeatingFactorialRectangle

namespace SeatingDegreeJets

noncomputable def partialJet (f : ℕ → ℝ) (J : ℕ) (x : ℝ) := ∑ j∈range J, f j*x^j

lemma partial_sum {I : Type*} (T : Finset I) (a : I → ℕ → ℝ) (z x : ℝ) (J : ℕ) :
    partialJet (fun j => z*∑ i∈T,a i j) J x=z*∑ i∈T,partialJet (a i) J x := by
  unfold partialJet
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring

noncomputable def rowCoeff (k r j : ℕ) := (-1:ℝ)^(k+r) * ∑ c∈range (k+1),coeff r k c j
noncomputable def rowMass (n k r : ℕ) [NeZero n] := (-1:ℝ)^(k+r) * ∑ c∈range (k+1),mass n r k c

def base (j : ℕ) := 4*2^(2*j)

lemma factor_bound (r k j : ℕ) : (k+1)*2^k*(major r k)^j ≤ 16^j*(base j)^k*(base j)^r := by
  have s : size r k ≤ 2^k*2^r := calc
    size r k ≤ (k+1)*(r+1) := by dsimp [size]; nlinarith [Nat.zero_le (k*r)]
    _ ≤ _ := Nat.mul_le_mul k.lt_two_pow_self r.lt_two_pow_self
  have add : (k+1)*2^k ≤ 4^k := by
    calc
      _ ≤ 2^k*2^k := Nat.mul_le_mul_right _ k.lt_two_pow_self
      _ = _ := (mul_pow 2 2 k).symm
  have castPow (i : ℕ) : (2^i)^(2*j)=(2^(2*j))^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm i]
  have cmp : (2^(2*j))^r ≤ (base j)^r :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide : 0<4)) _
  calc
    _ = ((k+1)*2^k)*(16^j*(size r k)^(2*j)) := by rw [major,mul_pow,pow_mul]
    _ ≤ 4^k*(16^j*(2^k*2^r)^(2*j)) := by gcongr
    _ = 16^j*(base j)^k*(2^(2*j))^r := by rw [mul_pow,castPow,castPow,base,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ cmp

lemma dominated (r k j : ℕ) : ((k+1:ℕ):ℝ)*weight r k*(major r k:ℝ)^j ≤
    (16:ℝ)^j*term (base j) k*term (base j) r := by
  have nat := factor_bound r k j
  have real : ((k+1:ℕ):ℝ)*2^k*(major r k:ℝ)^j ≤ (16:ℝ)^j*(base j:ℝ)^k*(base j:ℝ)^r := by exact_mod_cast nat
  calc
    _ = (((k+1:ℕ):ℝ)*2^k*(major r k:ℝ)^j)/((r.factorial:ℝ)*k.factorial) := by unfold weight; ring
    _ ≤ ((16:ℝ)^j*(base j:ℝ)^k*(base j:ℝ)^r)/((r.factorial:ℝ)*k.factorial) := div_le_div_of_nonneg_right real (by positivity)
    _ = _ := by unfold term; ring

lemma coefficient (k r j : ℕ) : |rowCoeff k r j| ≤ (16:ℝ)^j*term (base j) k*term (base j) r := by
  unfold rowCoeff
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _∈range (k+1),weight r k*(major r k:ℝ)^j := sum_le_sum fun c hc => coeff_bound r k c j (Nat.le_of_lt_succ (mem_range.mp hc))
    _ = ((k+1:ℕ):ℝ)*weight r k*(major r k:ℝ)^j := by simp; ring
    _ ≤ _ := dominated r k j

theorem row_error (n k r J : ℕ) [NeZero n] (room : 2*major r k≤n) :
    |rowMass n k r-partialJet (rowCoeff k r) J (n:ℝ)⁻¹| ≤
      (2*(16:ℝ)^J*(n:ℝ)⁻¹^J)*term (base J) k*term (base J) r := by
  let x := (n:ℝ)⁻¹
  unfold rowMass rowCoeff
  rw [partial_sum,←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _∈range (k+1), 2*weight r k*(major r k:ℝ)^J*x^J :=
      sum_le_sum fun c hc => layer_error n r k c J (Nat.le_of_lt_succ (mem_range.mp hc)) room
    _ = (2*x^J)*(((k+1:ℕ):ℝ)*weight r k*(major r k:ℝ)^J) := by simp; ring
    _ ≤ (2*x^J)*((16:ℝ)^J*term (base J) k*term (base J) r) :=
      mul_le_mul_of_nonneg_left (dominated r k J) (by dsimp [x]; positivity)
    _ = _ := by ring

end SeatingDegreeJets
end

section

open Finset Filter SeatingFactorialRectangle SeatingDegreeJets SeatingTagged SeatingLayerEstimates SeatingRodEstimates
open scoped Topology Classical

namespace SeatingRectangleJets

noncomputable def coefficient (j : ℕ) := total (fun k r => rowCoeff k r j)
noncomputable def moving (n j : ℕ) := rect (SeatingTruncation.cutoff n+1) (fun k r => rowCoeff k r j)

lemma exact_rect {n : ℕ} [NeZero n] (hn : 2<n) (L : ℕ) (small : L<n) :
    SeatingFixedCutoff.doubleAt n L L = rect (L+1) (fun k r => rowMass n k r) := by
  rw [SeatingFixedCutoff.doubleAt,dif_neg (NeZero.ne n),Finset.sum_div,rect]
  apply sum_congr rfl
  intro k hk
  have kn : k<n := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hk)) small
  rw [SeatingFixedCutoff.exact_mixed,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl; intro r _
  rw [mixed_profiles hn kn r,rowMass,pow_add]
  simp only [mass_eq,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl; intro c _; ring

lemma partial_rect (L J : ℕ) (x : ℝ) :
    partialJet (fun j => rect L (fun k r => rowCoeff k r j)) J x =
      rect L (fun k r => partialJet (rowCoeff k r) J x) := by
  have linear (a : ℕ → ℕ → ℝ) : partialJet (fun j => ∑ i∈range L,a i j) J x =
      ∑ i∈range L,partialJet (a i) J x := by simpa only [one_mul] using partial_sum (range L) a 1 x J
  unfold rect
  rw [linear]
  apply sum_congr rfl; intro k _
  exact linear _

/-- The constant in this bound is independent of n and of either finite cutoff. -/
theorem rect_error {n L : ℕ} [NeZero n] (hn : 2<n) (small : L<n) (hL : 4≤L) (power : L^8≤n) (J : ℕ) :
    |SeatingFixedCutoff.doubleAt n L L-partialJet (fun j => rect (L+1) (fun k r => rowCoeff k r j)) J (n:ℝ)⁻¹| ≤
      (2*(16:ℝ)^J*(n:ℝ)⁻¹^J)*(full (base J))^2 := by
  rw [exact_rect hn L small,partial_rect]
  have linear (f g : ℕ → ℕ → ℝ) : rect (L+1) f-rect (L+1) g=rect (L+1) (fun k r => f k r-g k r) := by
    simp only [rect,Finset.sum_sub_distrib]
  rw [linear]
  apply rect_bound (A:=(base J:ℝ)) (by positivity) (by positivity)
  intro k hk r hr
  have h := room_at_cutoff (Nat.le_of_lt_succ (mem_range.mp hr)) (Nat.le_of_lt_succ (mem_range.mp hk)) hL power
  exact row_error n k r J h

lemma truncation_tail (p j : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p*|coefficient j-moving n j|) atTop (𝓝 0) :=
  SeatingFactorialRectangle.negligible p (A:=(base j:ℝ)) (M:=(16:ℝ)^j) (by positivity) (by positivity)
    (fun k r => SeatingDegreeJets.coefficient k r j)

lemma from_abs (p : ℕ) (f : ℕ → ℝ)
    (lim : Tendsto (fun n : ℕ => (n:ℝ)^p*|f n|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^p*f n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,abs_mul,abs_pow,Nat.abs_cast] using lim

lemma decay (p : ℕ) (M : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)^p*((n:ℝ)⁻¹^(p+1)*M)) atTop (𝓝 0) := by
  have z : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have scaled := z.mul_const M
  rw [zero_mul] at scaled
  apply scaled.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos : (n:ℝ)≠0 := by positivity
  rw [pow_succ,inv_pow]; field_simp

open SeatingTruncation in
theorem negligible_moving (p : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p*
    |SeatingFixedCutoff.doubleAt n (cutoff n) (cutoff n)-partialJet (moving n) (p+1) (n:ℝ)⁻¹|) atTop (𝓝 0) := by
  let J := p+1
  let M := 2*(16:ℝ)^J*(full (base J))^2
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ (decay p M)
  filter_upwards [eventually_ge_atTop 3,cutoff_atTop.eventually_ge_atTop 4] with n hn hL
  let L := cutoff n
  have ln : L^8≤n := Nat.pow_nthRoot_le (.inl (by decide : 8≠0))
  have low : L<n := by
    have t : L^2≤L^8 := Nat.pow_le_pow_right (by change 1≤cutoff n; omega) (by decide)
    have big : L+1≤L^2 := by rw [pow_two]; have le : 4≤L := hL; nlinarith
    omega
  let : NeZero n := ⟨by omega⟩
  have e := rect_error (show 2<n by omega) low hL ln J
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ)≤(n:ℝ)^p by positivity)
  apply e.trans_eq
  dsimp [M,J]; ring

end SeatingRectangleJets
end

section

open Finset Filter OMA.S_oeis_a393831 SeatingTruncation SeatingDegreeJets SeatingRectangleJets
open scoped Topology

namespace SeatingAllOrders

/-- Infinite coefficient sums can replace the growing finite rectangle to any prescribed
order. Each individual coefficient has two absolutely summable factorial tails. -/
theorem extend (p J : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p*(partialJet (moving n) J (n:ℝ)⁻¹-
    partialJet SeatingRectangleJets.coefficient J (n:ℝ)⁻¹)) atTop (𝓝 0) := by
  have inverse : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let t (j n : ℕ) := (n:ℝ)^p*((moving n j-SeatingRectangleJets.coefficient j)*(n:ℝ)⁻¹^j)
  have one (j : ℕ) : Tendsto (t j) atTop (𝓝 0) := by
    have tail := from_abs p (fun n => SeatingRectangleJets.coefficient j-moving n j) (truncation_tail p j)
    have lim := tail.neg.mul (inverse.pow j)
    simp only [neg_zero,zero_mul] at lim
    apply lim.congr
    intro n; dsimp [t]; ring
  have lim := tendsto_finsetSum (range J) (fun j _ => one j)
  simp only [sum_const_zero] at lim
  apply lim.congr
  intro n
  dsimp only [partialJet,t]
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl; intro j _; ring

/-- Full inverse-power expansion for the actual fraction of catalogue permutations. -/
theorem probability (p : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p *
    ((count n:ℝ)/n.factorial-partialJet SeatingRectangleJets.coefficient (p+1) (n:ℝ)⁻¹)) atTop (𝓝 0) := by
  let a (n : ℕ) := SeatingFixedCutoff.doubleAt n (cutoff n) (cutoff n)
  let b (n : ℕ) := partialJet (moving n) (p+1) (n:ℝ)⁻¹
  have edges := from_abs p (fun n => (count n:ℝ)/n.factorial-a n) (SeatingDoubleLimit.negligible p)
  have jets := from_abs p (fun n => a n-b n) (negligible_moving p)
  have joined := (edges.add jets).add (extend p (p+1))
  simp only [add_zero] at joined
  apply joined.congr
  intro n; dsimp [a,b]; ring

noncomputable def coefficient (j : ℕ) := Real.exp 3 * SeatingRectangleJets.coefficient j

/-- The coefficients used by the officially stated first reduction step include the
normalization exp(3). Their low-order numerical identification is a separate assertion. -/
theorem normalized (p : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^p *
    (Real.exp 3*((count n:ℝ)/n.factorial)-∑ j∈range (p+1),coefficient j/(n:ℝ)^j)) atTop (𝓝 0) := by
  have lim := (probability p).const_mul (Real.exp 3)
  rw [mul_zero] at lim
  apply lim.congr
  intro n
  have e : (∑ j∈range (p+1),coefficient j/(n:ℝ)^j) =
      Real.exp 3 * partialJet SeatingRectangleJets.coefficient (p+1) (n:ℝ)⁻¹ := by
    rw [partialJet,mul_sum]
    apply sum_congr rfl; intro j _; simp only [coefficient,inv_pow,div_eq_mul_inv]; ring
  rw [e]; ring

end SeatingAllOrders
end

end

theorem OMA.solution : OMA.R_oeis_a393831_R1.H1 :=
  ⟨SeatingAllOrders.coefficient, SeatingAllOrders.normalized⟩
