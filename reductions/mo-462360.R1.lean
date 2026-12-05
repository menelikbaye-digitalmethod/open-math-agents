import OMAStatements.S_mo_462360

/-!
# Real-rootedness of the big-block partition polynomial for large thresholds

Source: Per Alexandersson, MathOverflow question 462360. The underlying
partition polynomial was registered in upstream PR #80914.
Credit: @sturdy4days

The coefficients after translating the variable by 1 count marked
collections of blocks. Ordering the marked blocks gives a positive
binomial recurrence with Bell numbers at its base. Explicit upper and
lower bounds at the saddle point for the Bell generating function give
alternating signs between successive dominant monomials when
j² ≥ 16n(1+log(n+2))². All complex roots in that range are real.

The remaining quadratic case asks for an integer inequality in ordinary
Bell numbers with j < 5808, hence n ≤ 17420. The higher-degree case concerns the complementary threshold
range in which at least three large blocks fit.
-/

namespace OMA.R_mo_462360_R1
open Finset Polynomial OMA.S_mo_462360

/-- The discriminant inequality for the remaining quadratic range. -/
def H1 : Prop :=
  ∀ n j : ℕ, 1 ≤ j → j < 5808 → 2*j < n → n < 3*j →
    let one (m : ℕ) := ∑ r ∈ Finset.Icc j m, m.choose r * (m-r).bell
    let two := ∑ r ∈ Finset.Icc j n, n.choose r * one (n-r)
    2*n.bell*two ≤ (one n)^2

/-- The residual problem in degree at least three. -/
def H2 : Prop :=
  ∀ n j : ℕ, 1 ≤ j → 3*j ≤ n →
    (j:ℝ)^2 < 16*(n:ℝ)*(1+Real.log ((n:ℝ)+2))^2 →
    ∀ z ∈ ((OMA.S_mo_462360.T n j).map (algebraMap ℝ ℂ)).roots, z.im=0

namespace BigBlockMoments
open Finset Polynomial

section
variable {α : Type*} [DecidableEq α]

theorem complement_sup {s : Finset α} (P : Finpartition s) {f : Finset (Finset α)}
    (hf : f ⊆ P.parts) : (P.parts \ f).sup id = s \ f.sup id := by
  ext x
  simp only [Finset.mem_sup, id_eq, Finset.mem_sdiff]
  constructor
  · rintro ⟨b, ⟨hb, hbf⟩, hxb⟩
    refine ⟨P.le hb hxb, ?_⟩
    rintro ⟨c, hc, hxc⟩
    obtain rfl := P.eq_of_mem_parts hb (hf hc) hxb hxc
    exact hbf hc
  · rintro ⟨hxs,hxf⟩
    obtain ⟨b,hb,hxb⟩ := P.exists_mem hxs
    exact ⟨b,⟨hb,fun hf' => hxf ⟨b,hf',hxb⟩⟩,hxb⟩

theorem part_heq {u v : Finset α} (h : u = v) {A : Finpartition u} {B : Finpartition v}
    (parts : A.parts = B.parts) : HEq A B := by
  subst v
  exact heq_of_eq (Finpartition.ext parts)

theorem bell_succ_choose (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), n.choose k * k.bell = (n+1).bell := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  rw [← Finset.sum_range_reflect (fun k => n.choose k * (n-k).bell)]
  apply Finset.sum_congr rfl
  intro k hk
  have h : k ≤ n := by simpa using hk
  simp [Nat.sub_sub_self h,Nat.choose_symm h]

theorem card_partitions (s : Finset α) : Fintype.card (Finpartition s) = s.card.bell := by
  classical
  let forgetPivot {s : Finset α} {a : α} (P : Finpartition s) (ha : a ∈ s) : Finpartition (s \ P.part a) :=
    P.ofSubset (parts := P.parts \ {P.part a}) Finset.sdiff_subset (by
      simpa using complement_sup P (Finset.singleton_subset_iff.mpr (P.part_mem.mpr ha)))
  have rest_powerset {s : Finset α} {a : α} (P : Finpartition s) (ha : a ∈ s) :
      s \ P.part a ∈ (s.erase a).powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_erase.mpr ⟨fun ex => hn (ex.symm ▸ P.mem_part ha),hx⟩
  have pivot_in_complement {s : Finset α} {a : α} {u : Finset α} (hu : u ∈ (s.erase a).powerset) (ha : a ∈ s) :
      a ∈ s \ u := Finset.mem_sdiff.mpr ⟨ha,fun h => Finset.notMem_erase _ _ (Finset.mem_powerset.mp hu h)⟩
  let addPivot {s : Finset α} {a : α} {u : Finset α} (hu : u ∈ (s.erase a).powerset) (ha : a ∈ s)
      (Q : Finpartition u) : Finpartition s :=
    Q.extend (Finset.nonempty_iff_ne_empty.mp ⟨a,pivot_in_complement hu ha⟩)
      Finset.disjoint_sdiff (sup_sdiff_cancel_right ((Finset.mem_powerset.mp hu).trans (Finset.erase_subset _ _)))
  have addPivot_part {s : Finset α} {a : α} {u : Finset α} (hu : u ∈ (s.erase a).powerset) (ha : a ∈ s)
      (Q : Finpartition u) : (addPivot hu ha Q).part a = s \ u :=
    (addPivot hu ha Q).part_eq_of_mem (Finset.mem_insert_self _ _) (pivot_in_complement hu ha)
  let pivotEquiv {s : Finset α} {a : α} (ha : a ∈ s) : Finpartition s ≃
      (Σ u : (s.erase a).powerset, Finpartition u.val) := {
    toFun P := ⟨⟨s \ P.part a, rest_powerset P ha⟩, forgetPivot P ha⟩
    invFun x := addPivot x.1.property ha x.2
    left_inv P := by
      apply Finpartition.ext
      change insert (s \ (s \ P.part a)) (P.parts \ {P.part a}) = P.parts
      rw [Finset.sdiff_sdiff_eq_self (P.part_subset a)]
      ext
      simp only [Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton]
      have := P.part_mem.mpr ha
      grind
    right_inv := by
      rintro ⟨⟨u,hu⟩,Q⟩
      have hu' : u ⊆ s := (Finset.mem_powerset.mp hu).trans (Finset.erase_subset _ _)
      have su : s \ (addPivot hu ha Q).part a = u := by
        rw [addPivot_part hu ha Q, Finset.sdiff_sdiff_eq_self hu']
      have hn : s \ u ∉ Q.parts := fun hh =>
        (Finset.mem_sdiff.mp (pivot_in_complement hu ha)).2 (Q.le hh (pivot_in_complement hu ha))
      apply Sigma.ext (Subtype.ext su)
      apply part_heq su
      change insert (s \ u) Q.parts \ {(addPivot hu ha Q).part a} = Q.parts
      rw [addPivot_part hu ha Q]
      ext b
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      grind
  }
  generalize hn : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero =>
      have z := Finset.card_eq_zero.mp hn
      subst s
      rw [Nat.bell_zero]
      apply Fintype.card_eq_one_iff.mpr
      exact ⟨Finpartition.empty _, fun P => Finpartition.ext (P.parts_eq_empty_iff.mpr rfl)⟩
    | succ n =>
      have hpos : 0 < s.card := by omega
      obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
      have hcard : (s.erase a).card = n := by rw [Finset.card_erase_of_mem ha,hn]; rfl
      rw [Fintype.card_congr (pivotEquiv ha), Fintype.card_sigma]
      calc
        _ = ∑ u : (s.erase a).powerset, u.val.card.bell := by
          apply Finset.sum_congr rfl
          intro u _
          have hu := Finset.card_le_card (Finset.mem_powerset.mp u.property)
          exact ih _ (by omega) _ rfl
        _ = ∑ u ∈ (s.erase a).powerset, u.card.bell :=
          Finset.sum_coe_sort (s.erase a).powerset (fun u => u.card.bell)
        _ = _ := by rw [Finset.sum_powerset_apply_card Nat.bell, hcard]; simpa using bell_succ_choose n

end

section
variable {α : Type*} [DecidableEq α]

theorem choose_point (m k : ℕ) : (k+1)*m.choose (k+1) = m*(m-1).choose k := by
  cases m with
  | zero => simp
  | succ m => simpa [mul_comm] using (Nat.add_one_mul_choose_eq m k).symm

theorem moment_succ (s : Finset α) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    let moment (s : Finset α) (j k : ℕ) : ℕ := ∑ P : Finpartition s, ((P.parts.filter fun b => j ≤ b.card).card.choose k)
    (k+1)*moment s j (k+1) = ∑ b ∈ s.powerset, if j ≤ b.card then moment (s \ b) j k else 0 := by
  classical
  intro moment
  let removeBlock {s b : Finset α} (P : Finpartition s) (hb : b ∈ P.parts) : Finpartition (s \ b) :=
    P.ofSubset (parts := P.parts \ {b}) Finset.sdiff_subset (by
      simpa using complement_sup P (Finset.singleton_subset_iff.mpr hb))
  let adjoinBlock {s b : Finset α} (hb : b ∈ s.powerset.erase ∅) (Q : Finpartition (s \ b)) :
      Finpartition s :=
    Q.extend (Finset.mem_erase.mp hb).1 Finset.disjoint_sdiff.symm
      (by rw [sup_comm]; exact sup_sdiff_cancel_right (Finset.mem_powerset.mp (Finset.mem_erase.mp hb).2))
  have part_member {s b : Finset α} {P : Finpartition s} (hb : b ∈ P.parts) : b ∈ s.powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨P.ne_bot hb,Finset.mem_powerset.mpr (P.le hb)⟩
  let pointedEquiv (s : Finset α) : (Σ P : Finpartition s, ↥P.parts) ≃
      (Σ b : ↥(s.powerset.erase ∅), Finpartition (s \ b.val)) := {
    toFun x := ⟨⟨x.2.val,part_member x.2.property⟩,removeBlock x.1 x.2.property⟩
    invFun x := ⟨adjoinBlock x.1.property x.2,⟨x.1.val,Finset.mem_insert_self _ _⟩⟩
    left_inv := by
      rintro ⟨P, b, hb⟩
      have hp : adjoinBlock (part_member hb) (removeBlock P hb) = P := by
        apply Finpartition.ext
        change insert b (P.parts \ {b}) = P.parts
        ext t
        simp only [Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton]
        grind
      apply Sigma.ext hp
      have cg {P Q : Finpartition s} (eqn : P = Q) {bb : ↥P.parts} {cc : ↥Q.parts}
          (eqb : bb.val = cc.val) : HEq bb cc := by
        subst Q
        exact heq_of_eq (Subtype.ext eqb)
      exact cg hp rfl
    right_inv := by
      rintro ⟨⟨b,hb⟩,Q⟩
      apply Sigma.ext
      · rfl
      apply heq_of_eq
      apply Finpartition.ext
      change insert b Q.parts \ {b} = Q.parts
      have hn : b ∉ Q.parts := fun h =>
        (Finset.mem_erase.mp hb).1 ((Finset.disjoint_sdiff.mono (le_refl _) (Q.le h)).eq_bot_of_le le_rfl)
      ext t
      simp only [Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton]
      grind
  }
  have pointed_choices {s : Finset α} (P : Finpartition s) (j k : ℕ) :
      (k+1) * (P.parts.filter fun b => j ≤ b.card).card.choose (k+1) =
      ∑ b : ↥P.parts, if j ≤ b.val.card then
        ((removeBlock P b.property).parts.filter fun a => j ≤ a.card).card.choose k else 0 := by
    classical
    let big := fun a : Finset α => j ≤ a.card
    have same : ∀ b : ↥P.parts, (if j ≤ b.val.card then
        ((removeBlock P b.property).parts.filter big).card.choose k else 0) =
        if big b.val then ((P.parts.filter big).card-1).choose k else 0 := by
      intro b
      by_cases h : big b.val
      · simp only [show j ≤ b.val.card from h, h, if_true]
        change ((P.parts \ {b.val}).filter big).card.choose k = _
        rw [Finset.sdiff_singleton_eq_erase, Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨b.property,h⟩)]
      · simp only [show ¬ j ≤ b.val.card from h,h,if_false]
    rw [Finset.sum_congr rfl (fun b _ => same b)]
    rw [Finset.sum_coe_sort P.parts (fun b => if big b then ((P.parts.filter big).card-1).choose k else 0)]
    rw [← Finset.sum_filter]
    simp [choose_point, big]
  let w := fun (b : Finset α) (Q : Finpartition (s \ b)) =>
    if j ≤ b.card then (Q.parts.filter fun a => j ≤ a.card).card.choose k else 0
  calc
    _ = ∑ P : Finpartition s, ∑ b : ↥P.parts, w b.val (removeBlock P b.property) := by
      dsimp only [moment]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => pointed_choices P j k
    _ = ∑ x : (Σ P : Finpartition s, ↥P.parts), w x.2.val (removeBlock x.1 x.2.property) :=
      (Fintype.sum_sigma' _).symm
    _ = ∑ x : (Σ b : ↥(s.powerset.erase ∅), Finpartition (s \ b.val)), w x.1.val x.2 :=
      Fintype.sum_equiv (pointedEquiv s) _ _ (fun _ => rfl)
    _ = ∑ b : ↥(s.powerset.erase ∅), if j ≤ b.val.card then moment (s \ b.val) j k else 0 := by
      rw [Fintype.sum_sigma' (fun (b : ↥(s.powerset.erase ∅)) (Q : Finpartition (s \ b.val)) => w b.val Q)]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : j ≤ b.val.card <;> simp [w,h,moment]
    _ = ∑ b ∈ s.powerset.erase ∅, if j ≤ b.card then moment (s \ b) j k else 0 :=
      Finset.sum_coe_sort _ (fun b => if j ≤ b.card then moment (s \ b) j k else 0)
    _ = _ := by
      apply Finset.sum_erase
      simp [show ¬ j = 0 by omega]

end

/-- Positive binomial convolution for all ordered marked-block coefficients. -/
theorem integer_system (j : ℕ) (hj : 1≤j) :
    ∃ v : ℕ → ℕ → ℕ, (∀ n, v 0 n = n.bell) ∧
      (∀ k n : ℕ, v (k+1) n = ∑ r ∈ Icc j n, n.choose r * v k (n-r)) ∧
      (∀ n k : ℕ, (k.factorial:ℝ) * (taylor 1 (OMA.S_mo_462360.T n j)).coeff k = v k n) := by
  classical
  let v : ℕ → ℕ → ℕ := Nat.rec (fun n => n.bell)
    (fun _ prev n => ∑ r ∈ Icc j n, n.choose r * prev (n-r))
  have av (k n : ℕ) : v (k+1) n=∑ r ∈ Icc j n, n.choose r*v k (n-r) := rfl
  refine ⟨v,fun _ => rfl,av,?_⟩
  intro n k
  let M (s : Finset (Fin n)) (l : ℕ) := ∑ P : Finpartition s,
    ((P.parts.filter fun b => j ≤ b.card).card.choose l)
  have zero (s : Finset (Fin n)) : M s 0 = s.card.bell := by simp [M,card_partitions]
  have step (s : Finset (Fin n)) (k : ℕ) : (k+1)*M s (k+1) =
      ∑ b ∈ s.powerset, if j ≤ b.card then M (s \ b) k else 0 :=
    moment_succ s hj k
  have spec (l : ℕ) (s : Finset (Fin n)) : v l s.card=l.factorial*M s l := by
    induction l generalizing s with
    | zero => simp [v,zero]
    | succ k ih =>
      rw [Nat.factorial_succ,mul_comm (k+1) k.factorial,mul_assoc,step,Finset.mul_sum]
      calc
        _ = ∑ b ∈ s.powerset, if j ≤ b.card then v k (s.card-b.card) else 0 := by
          rw [Finset.sum_powerset_apply_card (fun r => if j ≤ r then v k (s.card-r) else 0),av]
          simp only [nsmul_eq_mul,mul_ite,mul_zero]
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ fun _ _ => rfl
          ext r
          simp only [Finset.mem_Icc,Finset.mem_filter,Finset.mem_range]
          omega
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [← Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hb),ih]
          split_ifs <;> simp
  have E : (taylor 1 (OMA.S_mo_462360.T n j)).coeff k =
      (M (univ : Finset (Fin n)) k : ℝ) := by
    simp [OMA.S_mo_462360.T,M,map_sum,Polynomial.coeff_X_add_one_pow,Polynomial.finsetSum_coeff]
  rw [E,← Nat.cast_mul]
  exact_mod_cast (by simpa using (spec k (univ : Finset (Fin n))).symm :
      k.factorial*M (univ : Finset (Fin n)) k=v k n)

theorem coefficient_system (j : ℕ) (hj : 1≤j) :
    ∃ a : ℕ → ℕ → ℝ, (∀ k n : ℕ, 0 ≤ a k n) ∧
      (∀ k n : ℕ, ((k:ℝ)+1)*a (k+1) n=∑ r ∈ Icc j n, a k (n-r)/(r.factorial:ℝ)) ∧
      (∀ n, a 0 n = (n.bell:ℝ)/(n.factorial:ℝ)) ∧
      (∀ n k : ℕ, (taylor 1 (OMA.S_mo_462360.T n j)).coeff k = a k n*(n.factorial:ℝ)) := by
  obtain ⟨v,vz,vs,coeff⟩ := integer_system j hj
  let a (k n : ℕ) := (v k n:ℝ)/((k.factorial:ℝ)*(n.factorial:ℝ))
  refine ⟨a,fun k n => by dsimp [a]; positivity,?_,?_,?_⟩
  · intro k n
    dsimp only [a]
    rw [vs, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have comb : (n.choose r:ℝ)*(r.factorial:ℝ)*((n-r).factorial:ℝ) = (n.factorial:ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_Icc.mp hr).2
    rw [Nat.factorial_succ]
    push_cast
    have hn : (n.factorial:ℝ) ≠ 0 := by positivity
    have hk : (k.factorial:ℝ) ≠ 0 := by positivity
    have hs : (k:ℝ)+1 ≠ 0 := by positivity
    have hh : (r.factorial:ℝ) ≠ 0 := by positivity
    have hm : ((n-r).factorial:ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (norm := ring_nf) (v k (n-r):ℝ)*comb
  · intro n
    simp [a,vz n]
  · intro n k
    dsimp only [a]
    rw [←coeff n k]
    field_simp

end BigBlockMoments

/-! A finite-section proof of the Bell coefficient bound. The Bell
recurrence bounds the derivative of each Taylor section by its product
with exp; multiplication by exp(1 - exp x) then gives a decreasing function. -/

namespace BellUpper
open Finset

private theorem coefficient (n : ℕ) (r : ℝ) :
    (Nat.bell (n+1) : ℝ) / (n.factorial : ℝ) * r^n =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, r^p.1 / (p.1.factorial : ℝ) *
      ((Nat.bell p.2 : ℝ) / (p.2.factorial : ℝ) * r^p.2) := by
  rw [Nat.bell_succ',Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
  refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have hij' : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  subst n
  simp only [Nat.cast_mul, Nat.cast_add_choose ℝ, pow_add]
  field_simp

/-- The triangle of coefficients in the derivative is contained in the
rectangle obtained by multiplying the two nonnegative Taylor sections. -/
theorem slope_le (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (∑ i ∈ range m, (Nat.bell (i+1) : ℝ) / (i.factorial : ℝ) * r^i) ≤
      Real.exp r * (∑ i ∈ range (m+1), (Nat.bell i : ℝ)/(i.factorial : ℝ)*r^i) := by
  classical
  let S := range (m+1)
  let term := fun p : ℕ × ℕ => r^p.1 / (p.1.factorial : ℝ) *
      ((Nat.bell p.2 : ℝ) / (p.2.factorial : ℝ) * r^p.2)
  have hd : (↑(range m) : Set ℕ).PairwiseDisjoint Finset.HasAntidiagonal.antidiagonal := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun p hp hq => hab ?_
    exact (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hq)
  have sub : (range m).biUnion Finset.HasAntidiagonal.antidiagonal ⊆ S ×ˢ S := by
    intro ⟨i,j⟩ hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    have e : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    simp only [S,mem_product,mem_range] at hn ⊢
    omega
  calc
    _ = ∑ p ∈ (range m).biUnion Finset.HasAntidiagonal.antidiagonal, term p := by
      rw [sum_biUnion hd]
      exact sum_congr rfl fun n _ => coefficient n r
    _ ≤ ∑ p ∈ S ×ˢ S, term p :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by dsimp [term]; positivity)
    _ = (∑ i ∈ S, r^i / (i.factorial : ℝ)) * (∑ i ∈ range (m+1), (Nat.bell i : ℝ)/(i.factorial : ℝ)*r^i) := by
      rw [sum_product,Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hr (m+1))
      (by positivity)

theorem section_hasDerivAt (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ i ∈ range (m+1), (i.bell:ℝ)/i.factorial*y^i)
      (∑ i ∈ range m, ((i+1).bell:ℝ)/i.factorial*x^i) x := by
  let c (i : ℕ) : ℝ := (i.bell:ℝ)/i.factorial
  have h (i : ℕ) : HasDerivAt (fun y : ℝ => c i*y^i) (c i*((i:ℝ)*x^(i-1))) x :=
    (hasDerivAt_pow i x).const_mul _
  have hs := HasDerivAt.fun_sum (u:=range (m+1)) (fun i _ => h i)
  have hslope : (∑ i ∈ range (m+1), c i*((i:ℝ)*x^(i-1))) =
      ∑ i ∈ range m, ((i+1).bell:ℝ)/i.factorial*x^i := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    apply sum_congr rfl
    intro i _
    dsimp only [c]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hn : ((i+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  rwa [hslope] at hs

/-- A finite section with the Bell differential inequality is bounded by
the solution of f' = exp(x) f, f(0)=1 on the nonnegative real axis. -/
theorem exponential_barrier {P V : ℝ → ℝ}
    (deriv : ∀ x, HasDerivAt P (V x) x) (initial : P 0 = 1)
    (slope : ∀ x, 0 ≤ x → V x ≤ Real.exp x * P x)
    (r : ℝ) (hr : 0 ≤ r) : P r ≤ Real.exp (Real.exp r - 1) := by
  let f (x : ℝ) := Real.exp (1 - Real.exp x)*P x
  let vf (x : ℝ) := Real.exp (1 - Real.exp x)*(V x-Real.exp x*P x)
  have df (x : ℝ) : HasDerivAt f (vf x) x := by
    have de := ((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_exp x)).exp
    have prod := de.mul (deriv x)
    change HasDerivAt f (Real.exp (1-Real.exp x)*(0-Real.exp x)*P x+
       Real.exp (1-Real.exp x)*V x) x at prod
    have eq : vf x = Real.exp (1-Real.exp x)*(0-Real.exp x)*P x+Real.exp (1-Real.exp x)*V x := by
      dsimp [vf]
      ring
    rwa [eq]
  have anti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => (df x).hasDerivWithinAt)
    intro x hx
    have pos : 0 ≤ x := interior_subset hx
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (slope x pos))
  have hz : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr (le_refl _)
  have h := anti hz (Set.mem_Ici.mpr hr) hr
  change Real.exp (1-Real.exp r)*P r ≤ Real.exp (1-Real.exp 0)*P 0 at h
  simp only [Real.exp_zero,sub_self,initial,one_mul] at h
  have inv : Real.exp (1-Real.exp r) * Real.exp (Real.exp r-1) = 1 := by
    rw [←Real.exp_add]
    ring_nf
    exact Real.exp_zero
  exact (mul_le_mul_iff_right₀ (Real.exp_pos (1-Real.exp r))).mp (h.trans_eq inv.symm)

theorem section_le (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    (∑ i ∈ range (m+1), (Nat.bell i : ℝ)/(i.factorial : ℝ)*r^i) ≤ Real.exp (Real.exp r - 1) := by
  apply exponential_barrier (P:=fun r : ℝ => (∑ i ∈ range (m+1), (Nat.bell i : ℝ)/(i.factorial : ℝ)*r^i)) (section_hasDerivAt m) _ (slope_le m) r hr
  rw [Finset.sum_range_succ']
  simp

theorem coefficient_le (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (n.bell:ℝ)/(n.factorial:ℝ)*r^n ≤ Real.exp (Real.exp r-1) := by
  apply le_trans _ (section_le r hr n)
  apply Finset.single_le_sum (f:=fun i : ℕ => (i.bell:ℝ)/(i.factorial:ℝ)*r^i)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))

end BellUpper

namespace BellLower
open Finset

/-- Counting labelled colourings by their unlabelled fibres. The proof only
uses the Bell recurrence and the binomial theorem. -/
theorem pow_le_factorial_mul_bell (h n : ℕ) : h^n ≤ h.factorial * n.bell := by
  induction h generalizing n with
  | zero =>
    cases n <;> simp
  | succ h ih =>
    cases n with
    | zero => simp; exact Nat.factorial_pos (h+1)
    | succ n =>
      rw [pow_succ, Nat.factorial_succ, Nat.bell_succ]
      rw [← Nat.range_succ_eq_Iic, Nat.mul_comm ((h+1)^n), Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Finset.mul_sum]
      rw [Nat.add_comm h 1, add_pow]
      simp only [one_pow, one_mul]
      apply Finset.sum_le_sum
      intro k _hk
      have H := ih (n-k)
      nlinarith

/-- A finite upper log-Stirling bound, including its remainder. -/
theorem log_factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n:ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
    have h' : 0 < (k:ℝ)+1 := by positivity
    have bound := Real.log_le_sub_one_of_pos (div_pos h h')
    rw [Real.log_div h.ne' h'.ne'] at bound
    have eq : ((k:ℝ)/((k:ℝ)+1)-1)*((k:ℝ)+1) = -1 := by field_simp; ring
    have ineq := mul_le_mul_of_nonneg_right bound h'.le
    rw [eq] at ineq
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_add_one]
    nlinarith

/-- Increasing the positive saddle parameter to its ceiling costs at most one
copy of its logarithm in the entropy term x log x - x. -/
theorem entropy_round {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hstep : y≤x+1) (hy1 : 1≤y) :
    y*Real.log y-y ≤ x*Real.log x-x + Real.log y := by
  have hy := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  have eq : (y/x-1)*x = y-x := by field_simp
  rw [eq] at h'
  have h'' := mul_le_mul_of_nonneg_right hstep (Real.log_nonneg hy1)
  linarith

/-- Lower saddle envelope for the normalized Bell numbers, at the real saddle
r exp(r)=n. The loss is uniform, with all constants explicit. -/
theorem saddle_lower (n : ℕ) (hn : 1≤n) (r : ℝ) (hr : 0<r) (he : r*Real.exp r=(n:ℝ)) :
    Real.exp r - 1 - (n:ℝ)*Real.log r - (2+3*Real.log ((n:ℝ)+2))
      ≤ Real.log ((n.bell:ℝ) / (n.factorial:ℝ)) := by
  let l := ⌈Real.exp r⌉₊
  have hs := Real.exp_pos r
  have hl : Real.exp r ≤ (l:ℝ) := Nat.le_ceil _
  have hu : (l:ℝ) ≤ Real.exp r + 1 := (Nat.ceil_lt_add_one hs.le).le
  have hlpos : 0<(l:ℝ) := hs.trans_le hl
  have hln : 1≤l := Nat.ceil_pos.mpr hs
  have hnpos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hlf : (0:ℝ)<l.factorial := by positivity
  have hnf : (0:ℝ)<n.factorial := by positivity
  have hbell : 0<n.bell := by
    have h := pow_le_factorial_mul_bell 1 n
    simp at h; omega
  have hbr : (0:ℝ)<n.bell := by exact_mod_cast hbell
  have hp : (l:ℝ)^n ≤ (l.factorial:ℝ) * n.bell := by
    exact_mod_cast pow_le_factorial_mul_bell l n
  have loghp := Real.log_le_log (pow_pos hlpos n) hp
  rw [Real.log_pow, Real.log_mul hlf.ne' hbr.ne'] at loghp
  have loglh := log_factorial_upper l hln
  have lognh := log_factorial_upper n hn
  have entropy := entropy_round hs hl hu (by exact_mod_cast hln)
  rw [Real.log_exp] at entropy
  have logl := Real.log_le_log hs hl
  rw [Real.log_exp] at logl
  have nl := mul_le_mul_of_nonneg_left logl hnpos.le
  have logn : Real.log n = Real.log r + r := by
    rw [← he, Real.log_mul hr.ne' hs.ne', Real.log_exp]
  have ex : Real.exp r ≤ (n:ℝ)+1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) hs.le
    rw [Real.exp_neg, inv_mul_cancel₀ hs.ne'] at h
    linarith
  have loglu : Real.log l ≤ Real.log ((n:ℝ)+2) :=
    Real.log_le_log hlpos (by linarith)
  have lognu : Real.log n ≤ Real.log ((n:ℝ)+2) := Real.log_le_log hnpos (by linarith)
  have nln := congrArg (fun x : ℝ => (n:ℝ)*x) logn
  rw [Real.log_div hbr.ne' hnf.ne']
  nlinarith

end BellLower

namespace RawSaddle
open Real Set

/- Nonnegative saddle radii and uniform midpoint curvature of the Bell exponent,
including at zero. -/
set_option maxHeartbeats 800000 in
theorem exists_radius_curvature :
    ∃ W : ℝ → ℝ,
      (∀ m, 0 ≤ m → 0 ≤ W m ∧ W m*exp (W m)=m ∧ W m ≤ log (m+1)) ∧
      ∀ {n m j : ℝ}, 0 < j → j ≤ m → m+j ≤ n →
        j^2/(n*(1+log (n+2))) ≤ 2*(exp (W m)-1-m*log (W m)) - (exp (W (m-j))-1-(m-j)*log (W (m-j))) -
          (exp (W (m+j))-1-(m+j)*log (W (m+j))) := by
  classical
  let index (r : ℝ) := r * exp r
  let value (r : ℝ) := exp r - 1 - index r * log r

  have index_strict : StrictMonoOn index (Ici 0) := by
    intro a ha b _ hab
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hab (exp_le_exp.mpr hab.le) ha (exp_pos _)

  have exists_radius {m : ℝ} (hm : 0 ≤ m) : ∃r, 0 ≤ r ∧ index r=m := by
    have cont : Continuous index := by dsimp only [index]; fun_prop
    have em : 1 ≤ exp m := one_le_exp hm
    have high : m ≤ index m := by dsimp only [index]; nlinarith
    obtain ⟨r,hr,eq⟩ := intermediate_value_Icc hm cont.continuousOn
      (show m ∈ Icc (index 0) (index m) from ⟨by simpa [index] using hm,high⟩)
    exact ⟨r,hr.1,eq⟩

  let radius (m : ℝ) : ℝ := if hm : 0 ≤ m then (exists_radius hm).choose else 0

  have radius_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ radius m := by
    dsimp only [radius]
    rw [dif_pos hm]
    exact (exists_radius hm).choose_spec.1

  have index_radius {m : ℝ} (hm : 0 ≤ m) : index (radius m)=m := by
    dsimp only [radius]
    rw [dif_pos hm]
    exact (exists_radius hm).choose_spec.2

  have radius_pos {m : ℝ} (hm : 0 < m) : 0 < radius m := by
    have hr := radius_nonneg hm.le
    have eq := index_radius hm.le
    by_contra! bad
    rw [le_antisymm bad hr] at eq
    simp [index] at eq
    linarith

  have radius_mono {m n : ℝ} (hm : 0 ≤ m) (mn : m ≤ n) : radius m ≤ radius n :=
    (index_strict.le_iff_le (radius_nonneg hm) (radius_nonneg (hm.trans mn))).mp (by
      rwa [index_radius hm,index_radius (hm.trans mn)])

  have radius_le_log {m : ℝ} (hm : 0 ≤ m) : radius m ≤ log (m+1) := by
    let r := radius m
    have bound := mul_le_mul_of_nonneg_right (add_one_le_exp (-r)) (exp_pos r).le
    rw [exp_neg,inv_mul_cancel₀ (exp_ne_zero _)] at bound
    have eq : r*exp r=m := index_radius hm
    have le : exp r ≤ m+1 := by nlinarith
    simpa only [log_exp] using log_le_log (exp_pos r) le

  let corrected (M r : ℝ) := value r+(index r)^2/(2*M)
  let slope (M r : ℝ) := -log r+index r/M
  let speed (r : ℝ) := (1+r)*exp r

  have index_deriv (r : ℝ) : HasDerivAt index (speed r) r := by
    dsimp only [index, speed]
    apply ((hasDerivAt_id r).mul (hasDerivAt_exp r)).congr_deriv
    dsimp
    ring

  have value_cont : Continuous value := by
    have eq : value = fun r => exp r-1-exp r*(r*log r) := by
      funext r
      dsimp only [value, index]
      ring
    rw [eq]
    exact (continuous_exp.sub continuous_const).sub (continuous_exp.mul continuous_mul_log)

  have corrected_cont (M : ℝ) : Continuous (corrected M) := by
    dsimp only [corrected]
    exact value_cont.add (((continuous_id.mul continuous_exp).pow 2).div_const _)

  have corrected_deriv (M : ℝ) {r : ℝ} (hr : 0 < r) (hM : 0 < M) :
      HasDerivAt (corrected M) (speed r*slope M r) r := by
    have d := (((hasDerivAt_exp r).sub_const 1).sub ((index_deriv r).mul (hasDerivAt_log hr.ne'))).add
      (((index_deriv r).pow 2).div_const (2*M))
    apply d.congr_deriv
    dsimp only [slope, index, speed]
    field_simp
    ring

  have slope_deriv (M : ℝ) {r : ℝ} (hr : 0 < r) :
      HasDerivAt (slope M) (-r⁻¹+speed r/M) r :=
    (hasDerivAt_log hr.ne').neg.add ((index_deriv r).div_const M)

  have slope_anti {M R : ℝ} (hM : 0 < M) (bound : index R*(1+R) ≤ M) :
      AntitoneOn (slope M) (Ioc 0 R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc ..)
    · intro r hr
      exact (slope_deriv M hr.1).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      exact (slope_deriv M hr.1).hasDerivWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      have ir : index r ≤ index R := index_strict.monotoneOn hr.1.le (hr.1.le.trans hr.2.le) hr.2.le
      have h : index r*(1+r) ≤ M := (mul_le_mul ir (by linarith [hr.2] : 1+r ≤ 1+R)
        (by linarith [hr.1]) (mul_nonneg (hr.1.le.trans hr.2.le) (exp_pos _).le)).trans bound
      have x : speed r/M ≤ 1/r := (div_le_div_iff₀ hM hr.1).mpr (by
        dsimp only [speed, index] at h ⊢
        nlinarith only [h])
      linarith only [show speed r/M ≤ r⁻¹ by simpa using x]

  have tangent {M R s t : ℝ} (hM : 0 < M) (cap : index R*(1+R) ≤ M)
      (hs : 0 < s) (sr : s ≤ R) (ht : 0 ≤ t) (tr : t ≤ R) :
      corrected M t ≤ corrected M s+slope M s*(index t-index s) := by
    let f := fun x => corrected M x-slope M s*index x
    have cont : Continuous f := (corrected_cont M).sub
      (continuous_const.mul (continuous_id.mul continuous_exp))
    have der (x : ℝ) (hx : 0 < x) : HasDerivAt f (speed x*(slope M x-slope M s)) x := by
      apply ((corrected_deriv M hx hM).sub ((index_deriv x).const_mul (slope M s))).congr_deriv
      ring
    have anti := slope_anti hM cap
    have fs : f t ≤ f s := by
      rcases le_total t s with ts|st
      · have mono : MonotoneOn f (Icc 0 s) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) cont.continuousOn
          · intro x hx
            rw [interior_Icc] at hx
            exact (der x hx.1).hasDerivWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            have sx : 0 ≤ speed x := mul_nonneg (by linarith [hx.1]) (exp_pos _).le
            exact mul_nonneg sx (sub_nonneg.mpr (anti ⟨hx.1,hx.2.le.trans sr⟩ ⟨hs,sr⟩ hx.2.le))
        exact mono ⟨ht,ts⟩ ⟨hs.le,le_rfl⟩ ts
      · have decreasing : AntitoneOn f (Icc s R) := by
          apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) cont.continuousOn
          · intro x hx
            rw [interior_Icc] at hx
            exact (der x (hs.trans hx.1)).hasDerivWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            have sx : 0 ≤ speed x := mul_nonneg (by linarith [hx.1]) (exp_pos _).le
            exact mul_nonpos_of_nonneg_of_nonpos sx
              (sub_nonpos.mpr (anti ⟨hs,sr⟩ ⟨hs.trans hx.1,hx.2.le⟩ hx.1.le))
        exact decreasing ⟨le_rfl,sr⟩ ⟨st,tr⟩ st
    dsimp [f] at fs
    linarith only [fs]

  have curvature {n m j : ℝ} (hj : 0 < j) (jm : j ≤ m) (mn : m+j ≤ n) :
      j^2/(n*(1+log (n+2))) ≤ 2*value (radius m)-value (radius (m-j))-value (radius (m+j)) := by
    let M := n*(1+log (n+2))
    have hm : 0 < m := hj.trans_le jm
    have hn : 0 < n := by linarith
    have hlog : 0 ≤ log (n+2) := log_nonneg (by linarith)
    have hM : 0 < M := mul_pos hn (by linarith)
    have ir := index_radius hn.le
    have lr := radius_le_log hn.le
    have ll : log (n+1) ≤ log (n+2) := log_le_log (by positivity) (by linarith)
    have cap : index (radius n)*(1+radius n) ≤ M := by
      rw [ir]
      exact mul_le_mul_of_nonneg_left (by linarith) hn.le
    have mid : m ≤ n := by linarith
    have left : 0 ≤ m-j := by linarith
    have right : 0 ≤ m+j := by linarith
    have t1 := tangent hM cap (radius_pos hm) (radius_mono hm.le mid)
      (radius_nonneg left) (radius_mono left (by linarith))
    have t2 := tangent hM cap (radius_pos hm) (radius_mono hm.le mid)
      (radius_nonneg right) (radius_mono right mn)
    dsimp only [corrected] at t1 t2
    rw [index_radius left,index_radius hm.le] at t1
    rw [index_radius right,index_radius hm.le] at t2
    change j^2/M ≤ _
    field_simp [hM.ne'] at t1 t2 ⊢
    nlinarith only [t1,t2]

  refine ⟨radius,fun m hm => ⟨radius_nonneg hm,index_radius hm,radius_le_log hm⟩,?_⟩
  intro n m j hj jm mn
  have hm : 0 ≤ m := hj.le.trans jm
  simpa only [value,index_radius hm,index_radius (sub_nonneg.mpr jm),index_radius (add_nonneg hm hj.le)] using
    curvature hj jm mn

end RawSaddle

/-! Strong separation of coefficient ratios produces alternating signs at
explicit negative arguments. The estimates concern a finite polynomial. -/
namespace SeparatedCoefficients

private theorem chain {f : ℕ → ℝ} {a b : ℕ} (h : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → f i ≤ f (i+1)) : f a ≤ f b := by
  induction b with
  | zero => simp_all
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with eq|lt
    · rw [eq]
    · exact (ih (by omega) (fun i hi hb => step i hi (by omega))).trans (step b (by omega) (by omega))

/-- A single coefficient dominates the other terms of a polynomial at the
chosen argument, forcing its sign there. -/
theorem dominant_sign {c : ℕ → ℝ} {d i : ℕ} (hi : i ≤ d) (r : ℝ) (hr : 0 < r)
    (positive : ∀ t ≤ d, 0 < c t)
    (small : ∀ t ≤ d, t ≠ i → c t * r^t ≤ c i * r^i / (d+1:ℕ)) :
    0 < (-1:ℝ)^i * ∑ t ∈ Finset.range (d+1), c t * (-r)^t := by
  have member : i ∈ Finset.range (d+1) := Finset.mem_range.mpr (by omega)
  let rest := (Finset.range (d+1)).erase i
  let bound := c i * r^i / (d+1:ℕ)
  let term (t : ℕ) := (-1:ℝ)^i * (c t * (-r)^t)
  have central : term i = c i * r^i := by
    simp only [term,neg_eq_neg_one_mul r,mul_pow]
    have sq : (-1:ℝ)^i*(-1)^i=1 := by rw [← mul_pow]; norm_num
    calc
      _ = ((-1:ℝ)^i * (-1)^i)*(c i * r^i) := by ring
      _ = _ := by rw [sq,one_mul]
  have lower (t : ℕ) (ht : t ∈ rest) : -bound ≤ term t := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ht
    have td := Finset.mem_range.mp mem
    have h := small t (by omega) ne
    have ab : |term t| = c t*r^t := by simp [term,abs_mul,abs_pow,abs_of_pos (positive t (by omega)),abs_of_pos hr]
    exact (abs_le.mp (ab.trans_le h)).1
  have count : rest.card = d := by simp [rest,Finset.card_erase_of_mem member]
  have sumLow := Finset.sum_le_sum lower
  change (∑ _ ∈ rest, -bound) ≤ ∑ x ∈ rest, term x at sumLow
  simp only [Finset.sum_const,count,nsmul_eq_mul] at sumLow
  rw [Finset.mul_sum]
  change 0 < ∑ t ∈ Finset.range (d+1), term t
  rw [← Finset.sum_erase_add _ _ member,central]
  have main : 0 < c i*r^i := mul_pos (positive i hi) (pow_pos hr _)
  have pos : (0:ℝ) < ↑(d+1) := by positivity
  have gap : 0 < c i*r^i - (d:ℝ)*bound := by
    dsimp [bound]
    field_simp
    push_cast
    nlinarith only [main]
  change _ ≤ ∑ t ∈ (Finset.range (d+1)).erase i, term t at sumLow
  linarith

/-- Explicit radii certifying all sign changes when consecutive coefficient
ratios grow by at least (d+1)^2. -/
theorem separated_signs {d : ℕ} {c : ℕ → ℝ} (hd : 1 ≤ d)
    (pos : ∀ i ≤ d, 0 < c i)
    (ratio : ∀ i, i+2 ≤ d → ((d+1:ℕ):ℝ)^2 * (c i*c (i+2)) ≤ c (i+1)^2) :
    ∃ r : ℕ → ℝ, (∀ i ≤ d, 0 < r i) ∧ (∀ i < d, r i < r (i+1)) ∧
      ∀ i ≤ d, 0 < (-1:ℝ)^i * ∑ t ∈ Finset.range (d+1), c t * (-(r i))^t := by
  let Q : ℝ := d+1
  let u (i : ℕ) := c i / c (i+1)
  have one : 1 < Q := by dsimp [Q]; exact_mod_cast (by omega : 1<d+1)
  have qpos : 0 < Q := by linarith
  have up (i : ℕ) (id : i<d) : 0 < u i := div_pos (pos _ (by omega)) (pos _ (by omega))
  have sep (i : ℕ) (id : i+2 ≤ d) : Q^2*u i ≤ u (i+1) := by
    dsimp [u]
    have h := ratio i id
    push_cast at h
    rw [← mul_div_assoc, div_le_div_iff₀ (pos (i+1) (by omega)) (pos (i+2) id)]
    dsimp [Q]
    nlinarith only [h]
  have mono {a b : ℕ} (ab : a≤b) (bd : b<d) : u a ≤ u b := by
    apply chain ab
    intro t _ tb
    have h := sep t (by omega)
    nlinarith [up t (by omega), show 0 ≤ (Q^2-1)*u t from mul_nonneg (by nlinarith) (up t (by omega)).le]
  let r (i : ℕ) := if i=0 then u 0 / Q else Q*u (i-1)
  have rp (i : ℕ) (id : i≤d) : 0 < r i := by
    dsimp [r]
    split_ifs
    · exact div_pos (up 0 (by omega)) qpos
    · exact mul_pos qpos (up _ (by omega))
  have left {t i : ℕ} (ti : t < i) (id : i≤d) : Q*u t ≤ r i := by
    simp only [r,if_neg (show i≠0 by omega)]
    exact mul_le_mul_of_nonneg_left (mono (by omega) (by omega)) qpos.le
  have right {t i : ℕ} (it : i≤t) (td : t<d) : Q*r i ≤ u t := by
    cases i with
    | zero =>
      change Q*(u 0/Q) ≤ u t
      rw [mul_comm,div_mul_cancel₀ _ qpos.ne']
      exact mono it td
    | succ i =>
      simpa [r,pow_two,mul_assoc] using (sep i (by omega)).trans (mono it td)
  refine ⟨r,rp,?_,?_⟩
  · intro i id
    have l := left (t:=i) (i:=i+1) (by omega) (by omega)
    have h := right (le_refl i) id
    nlinarith [mul_lt_mul_of_pos_right one (rp i id.le),
      mul_lt_mul_of_pos_right one (up i id)]
  · intro i id
    apply dominant_sign id _ (rp _ id) pos
    intro t td ne
    let w (k : ℕ) := c k * (r i)^k
    have wp (k : ℕ) (kd : k≤d) : 0 < w k := mul_pos (pos k kd) (pow_pos (rp _ id) _)
    have goUp {k : ℕ} (ki : k < i) : Q*w k ≤ w (k+1) := by
      have h := left ki id
      dsimp [u] at h
      rw [← mul_div_assoc,div_le_iff₀ (pos _ (by omega))] at h
      dsimp [w]
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right h (pow_pos (rp i id) k).le]
    have goDown {k : ℕ} (ik : i≤k) (kd : k<d) : Q*w (k+1) ≤ w k := by
      have h := right ik kd
      dsimp [u] at h
      rw [le_div_iff₀ (pos _ (by omega))] at h
      dsimp [w]
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right h (pow_pos (rp i id) k).le]
    change w t ≤ w i / _
    rw [le_div_iff₀ (by positivity)]
    push_cast
    change w t * Q ≤ w i
    rw [mul_comm]
    rcases lt_or_gt_of_ne ne with lt|gt
    · apply (goUp lt).trans
      apply chain (a:=t+1) (by omega)
      intro j _ ji
      exact (le_mul_of_one_le_left (wp j (by omega)).le one.le).trans (goUp ji)
    · have dec : -w i ≤ -w (t-1) := by
        apply chain (f:=fun k => -w k) (by omega : i≤t-1)
        intro j ij jt
        apply neg_le_neg
        exact (le_mul_of_one_le_left (wp (j+1) (by omega)).le one.le).trans (goDown ij (by omega))
      have last := goDown (k:=t-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at last
      linarith

end SeparatedCoefficients

/-! Alternating signs and complete isolation of the roots of a real polynomial. -/

open Polynomial
namespace SignRoots

/-- Each successive pair of samples with opposite signs contains one zero. The chosen
zeros are strictly ordered because the intervening open intervals are disjoint. -/
theorem interval_zeros {d : ℕ} {f : ℝ → ℝ} (cont : Continuous f)
    (sample : Fin (d+1) → ℝ) (inc : StrictMono sample)
    (cross : ∀ i : Fin d, f (sample i.castSucc) * f (sample i.succ) < 0) :
    ∃ y : Fin d → ℝ, StrictMono y ∧ ∀ i : Fin d,
      sample i.castSucc < y i ∧ y i < sample i.succ ∧ f (y i) = 0 := by
  have one (i : Fin d) : ∃ y ∈ Set.Ioo (sample i.castSucc) (sample i.succ), f y=0 := by
    have order := (inc (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le
    rcases mul_neg_iff.mp (cross i) with h|h
    · exact intermediate_value_Ioo' order cont.continuousOn ⟨h.2,h.1⟩
    · exact intermediate_value_Ioo order cont.continuousOn ⟨h.1,h.2⟩
  choose y inside zero using one
  refine ⟨y,?_,fun i => ⟨(inside i).1,(inside i).2,zero i⟩⟩
  intro i j hij
  have le : i.succ ≤ j.castSucc := hij
  exact (inside i).2.trans_le ((inc.monotone le).trans (inside j).1.le)

/-- The root multiset over C has only real elements once an injection of d real roots
is known and d is an upper bound on the degree. -/
theorem real_of_distinct_roots {p : ℝ[X]} {d : ℕ} (degree : p.natDegree ≤ d)
    (y : Fin d → ℝ) (distinct : Function.Injective y) (root : ∀ i, p.eval (y i)=0) :
    ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im=0 := by
  classical
  by_cases h0 : p=0
  · simp [h0]
  have subset : Finset.univ.image y ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots h0).mpr (root i))
  have bound := (Finset.card_le_card subset).trans (Multiset.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ distinct,Finset.card_univ,Fintype.card_fin] at bound
  have split := splits_iff_card_roots.mpr (le_antisymm (card_roots' p) (degree.trans bound))
  intro z hz
  rw [split.roots_map,Multiset.mem_map] at hz
  obtain ⟨x,_,rfl⟩ := hz
  rfl

/-- Degree-many alternating intervals account for every complex root. -/
theorem real_roots_of_crossings {p : ℝ[X]} {d : ℕ} (degree : p.natDegree ≤ d)
    (sample : Fin (d+1) → ℝ) (inc : StrictMono sample)
    (cross : ∀ i : Fin d, p.eval (sample i.castSucc) * p.eval (sample i.succ) < 0) :
    ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im=0 := by
  obtain ⟨y,mono,location⟩ := interval_zeros p.continuous sample inc cross
  exact real_of_distinct_roots degree y mono.injective (fun i => (location i).2.2)

private theorem signed_product {d : ℕ} {f : ℝ → ℝ} (r : ℕ → ℝ)
    (signs : ∀ i≤d, 0<(-1:ℝ)^i*f (r i)) (i : Fin d) : f (r i) * f (r (i+1)) < 0 := by
  have lo := signs i i.isLt.le
  have hi := signs (i+1) i.isLt
  rw [pow_succ] at hi
  rcases neg_one_pow_eq_or ℝ i.val with h|h
  · simp [h] at lo hi
    exact mul_neg_of_pos_of_neg lo hi
  · simp [h] at lo hi
    exact mul_neg_of_neg_of_pos lo hi

/-- Increasing sample radii isolate d real roots at their negative arguments. -/
theorem roots_between_radii {p : ℝ[X]} {d : ℕ} (r : ℕ → ℝ)
    (inc : ∀ i<d, r i<r (i+1))
    (signs : ∀ i≤d, 0<(-1:ℝ)^i*p.eval (-r i)) :
    ∃ y : Fin d → ℝ, StrictMono y ∧ ∀ i : Fin d,
      r i < y i ∧ y i < r (i+1) ∧ p.eval (-y i)=0 := by
  apply interval_zeros (f := fun t => p.eval (-t)) (p.continuous.comp continuous_neg)
    (fun i : Fin (d+1) => r i)
  · exact Fin.strictMono_iff_lt_succ.mpr (fun i => inc i.val i.isLt)
  · exact signed_product (f := fun t => p.eval (-t)) r signs

/-- Negative-argument sign certificate in the literal complex-root format of MO 462360. -/
theorem real_roots_of_radii {p : ℝ[X]} {d : ℕ} (degree : p.natDegree ≤ d)
    (r : ℕ → ℝ) (inc : ∀ i<d, r i<r (i+1))
    (signs : ∀ i≤d, 0<(-1:ℝ)^i*p.eval (-r i)) :
    ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im=0 := by
  obtain ⟨y,mono,location⟩ := roots_between_radii r inc signs
  exact real_of_distinct_roots degree (fun i => -y i)
    (fun _ _ h => mono.injective (neg_injective h)) (fun i => (location i).2.2)

end SignRoots

namespace MarkedBounds
open Finset

/- Factorial normalization, geometric upper bound, and minimal marked blocks. -/
theorem estimates {j : ℕ} {a : ℕ → ℕ → ℝ}
    (nn : ∀ k n, 0 ≤ a k n)
    (step : ∀ k n : ℕ, ((k:ℝ)+1)*a (k+1) n = ∑ s ∈ Icc j n, a k (n-s)/(s.factorial:ℝ))
    (k m : ℕ) :
    a 0 m ≤ a k (k*j+m)*(k.factorial:ℝ)*(j.factorial:ℝ)^k ∧
    ∀ {r E : ℝ}, 0<r → r/((j:ℝ)+1)<1 → (∀ n, a 0 n*r^n ≤ E) →
      a k (k*j+m)*(k.factorial:ℝ)*(j.factorial:ℝ)^k*r^m ≤ E*((1-r/((j:ℝ)+1))⁻¹)^k := by
  let scaled (j : ℕ) (a : ℕ → ℕ → ℝ) (k n : ℕ) : ℝ :=
    a k n * (k.factorial : ℝ) * (j.factorial : ℝ)^k

  have scaled_step {j : ℕ} {a : ℕ → ℕ → ℝ}
      (step : ∀ k n : ℕ, ((k:ℝ)+1)*a (k+1) n = ∑ s ∈ Icc j n, a k (n-s)/(s.factorial:ℝ))
      (k n : ℕ) :
      scaled j a (k+1) n = ∑ s ∈ Icc j n, scaled j a k (n-s) * ((j.factorial:ℝ)/s.factorial) := by
    dsimp only [scaled]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
    calc
      _ = (((k:ℝ)+1)*a (k+1) n) * ((k.factorial:ℝ) * (j.factorial:ℝ)^k * j.factorial) := by ring
      _ = _ := by
        rw [step,Finset.sum_mul]
        apply sum_congr rfl
        intro s _
        ring

  have tail_bound (j n : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : r / ((j:ℝ)+1) < 1) :
      ∑ s ∈ Icc j n, ((j.factorial:ℝ)/s.factorial) * r^s
        ≤ r^j * (1-r/((j:ℝ)+1))⁻¹ := by
    let q := r/((j:ℝ)+1)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have one : 0 < 1-q := by dsimp [q]; linarith
    rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
    calc
      _ ≤ ∑ t ∈ range (n+1-j), r^j*q^t := by
        apply sum_le_sum
        intro t _
        have fac : (j.factorial:ℝ)*((j:ℝ)+1)^t ≤ (j+t).factorial := by
          exact_mod_cast (Nat.factorial_mul_pow_le_factorial (m:=j) (n:=t))
        have frac : (j.factorial:ℝ)/(j+t).factorial ≤ 1/((j:ℝ)+1)^t := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          simpa using fac
        calc
          _ ≤ (1/((j:ℝ)+1)^t)*r^(j+t) := mul_le_mul_of_nonneg_right frac (pow_nonneg hr _)
          _ = _ := by simp only [q,div_pow,pow_add]; ring
      _ = r^j*(∑ t ∈ range (n+1-j), q^t) := (mul_sum _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
        change _ ≤ (1-q)⁻¹
        rw [← one_div, le_div_iff₀ one, geom_sum_mul_neg]
        linarith [pow_nonneg hq (n+1-j)]

  have weighted {j : ℕ} {a : ℕ → ℕ → ℝ}
      (nn : ∀ k n, 0 ≤ a k n)
      (step : ∀ k n : ℕ, ((k:ℝ)+1)*a (k+1) n = ∑ s ∈ Icc j n, a k (n-s)/(s.factorial:ℝ))
      {r E : ℝ} (hr : 0 ≤ r) (h : r/((j:ℝ)+1)<1) (base : ∀ n, a 0 n*r^n ≤ E)
      (k n : ℕ) :
      scaled j a k n * r^n ≤ E*(r^j*(1-r/((j:ℝ)+1))⁻¹)^k := by
    let u := r^j*(1-r/((j:ℝ)+1))⁻¹
    have hu : 0 ≤ u := by
      dsimp [u]
      exact mul_nonneg (pow_nonneg hr _) (inv_nonneg.mpr (sub_nonneg.mpr h.le))
    have he : 0 ≤ E := (mul_nonneg (nn 0 0) (pow_nonneg hr 0)).trans (base 0)
    change _ ≤ E*u^k
    induction k generalizing n with
    | zero => simpa [scaled] using base n
    | succ k ih =>
      rw [scaled_step step, sum_mul]
      calc
        _ ≤ ∑ s ∈ Icc j n, (E*u^k) * (((j.factorial:ℝ)/s.factorial)*r^s) := by
          apply sum_le_sum
          intro s hs
          have decomp : r^n = r^(n-s)*r^s := by rw [← pow_add,Nat.sub_add_cancel (mem_Icc.mp hs).2]
          rw [decomp]
          calc
            _ = (scaled j a k (n-s)*r^(n-s))*(((j.factorial:ℝ)/s.factorial)*r^s) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (ih (n-s)) (by positivity)
        _ = (E*u^k) * ∑ s ∈ Icc j n, ((j.factorial:ℝ)/s.factorial)*r^s := (mul_sum _ _ _).symm
        _ ≤ (E*u^k)*u := mul_le_mul_of_nonneg_left (tail_bound j n hr h) (mul_nonneg he (pow_nonneg hu _))
        _ = E*u^(k+1) := by rw [pow_succ]; ring

  have upper {j : ℕ} {a : ℕ → ℕ → ℝ}
      (nn : ∀ k n, 0 ≤ a k n)
      (step : ∀ k n : ℕ, ((k:ℝ)+1)*a (k+1) n = ∑ s ∈ Icc j n, a k (n-s)/(s.factorial:ℝ))
      {r E : ℝ} (hr : 0 < r) (h : r/((j:ℝ)+1)<1) (base : ∀ n, a 0 n*r^n ≤ E)
      (k m : ℕ) :
      a k (k*j+m) * (k.factorial:ℝ) * (j.factorial:ℝ)^k * r^m
        ≤ E*((1-r/((j:ℝ)+1))⁻¹)^k := by
    apply (le_of_mul_le_mul_right · (pow_pos (pow_pos hr j) k))
    calc
      _ = scaled j a k (k*j+m) * r^(k*j+m) := by
        rw [pow_add, Nat.mul_comm k j, pow_mul]; dsimp only [scaled]; ring
      _ ≤ _ := weighted nn step hr.le h base k (k*j+m)
      _ = _ := by rw [mul_pow]; ring

  have lower {j : ℕ} {a : ℕ → ℕ → ℝ}
      (nn : ∀ k n, 0 ≤ a k n)
      (step : ∀ k n : ℕ, ((k:ℝ)+1)*a (k+1) n = ∑ s ∈ Icc j n, a k (n-s)/(s.factorial:ℝ))
      (k m : ℕ) : a 0 m ≤ a k (k*j+m)*(k.factorial:ℝ)*(j.factorial:ℝ)^k := by
    change a 0 m ≤ scaled j a k (k*j+m)
    induction k with
    | zero => simp [scaled]
    | succ k ih =>
      rw [scaled_step step]
      have mem : j ∈ Icc j ((k+1)*j+m) := by rw [mem_Icc, Nat.succ_mul]; omega
      have H := single_le_sum (f := fun s => scaled j a k ((k+1)*j+m-s) * ((j.factorial:ℝ)/s.factorial))
        (fun s _ => by dsimp [scaled]; positivity [nn k ((k+1)*j+m-s)]) mem
      have sub : (k+1)*j+m-j = k*j+m := by rw [Nat.succ_mul]; omega
      have hj : (j.factorial:ℝ) ≠ 0 := by positivity
      exact ih.trans (by simpa [sub, hj] using H)
  exact ⟨lower nn step k m, fun hr h base => upper nn step hr h base k m⟩
end MarkedBounds

namespace MarkedEnvelope
open Real

/-- The shifted marking tail contributes at most one unit to the logarithm
throughout the upper-threshold region. -/
theorem log_tail {n j k L r : ℝ} (hn : 1≤n) (hj : 0<j) (hk : 0≤k)
    (hkj : k*j≤n) (hL : 1≤L) (hr : 0≤r) (hrL : r≤L)
    (growth : 16*n*L^2≤j^2) :
    -(k*log (1-r/(j+1))) ≤ 1 := by
  have hL' : 0<L := by linarith
  have hj' : 0<j+1 := by linarith
  have big : (4*L)^2 ≤ j^2 := by
    have t := mul_le_mul_of_nonneg_right hn (sq_nonneg L)
    nlinarith
  have four : 4*L ≤ j := by nlinarith [sq_nonneg (j-4*L)]
  let x := r/(j+1)
  have hx : 0≤x := div_nonneg hr hj'.le
  have hhalf : x≤1/2 := (div_le_iff₀ hj').mpr (by linarith)
  have hx1 : 0<1-x := by linarith
  have temp := log_le_sub_one_of_pos (inv_pos.mpr hx1)
  rw [log_inv] at temp
  have invb : (1-x)⁻¹-1 ≤ 2*x := by
    rw [sub_le_iff_le_add]
    rw [inv_le_iff_one_le_mul₀ hx1]
    nlinarith [mul_nonneg hx (by linarith : 0≤1-2*x)]
  have t := mul_le_mul_of_nonneg_left (temp.trans invb) hk
  have ng : 2*n*L≤j^2 := by
    have nn : 0≤n := by linarith
    have ll := mul_le_mul_of_nonneg_right hL hL'.le
    nlinarith [mul_le_mul_of_nonneg_left ll nn,mul_nonneg nn hL'.le]
  have bound : 2*(k*r)≤j+1 := by
    have a := mul_le_mul_of_nonneg_left hrL hk
    have b := mul_le_mul_of_nonneg_right hkj hL'.le
    have c : 2*(k*r)*j ≤ 2*n*L := by nlinarith [mul_le_mul_of_nonneg_right a hj.le]
    have d : 2*(k*r) ≤ j := (le_of_mul_le_mul_right (a:=j) (by nlinarith) hj)
    linarith
  have hxk : k*(2*x) ≤ 1 := by
    dsimp [x]
    rw [←mul_div_assoc, ←mul_div_assoc, div_le_one hj']
    linarith
  linarith

open Filter Topology Set

private theorem endpoint {v : ℝ} (j k : ℕ)
    (upper : ∀ r : ℝ, 0<r → r/((j:ℝ)+1)<1 →
        v ≤ exp (exp r-1) * ((1-r/((j:ℝ)+1))⁻¹)^k) : v≤1 := by
  let f : ℝ → ℝ := fun r => exp (exp r-1)*((1-r/((j:ℝ)+1))⁻¹)^k
  have cont : ContinuousAt f 0 := by
    dsimp [f]
    fun_prop (disch := norm_num)
  have lim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [f] using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) cont.tendsto)
  apply ge_of_tendsto lim
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  have below : ∀ᶠ r : ℝ in 𝓝[>] 0, r<(j:ℝ)+1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [pos,below] with r hr hj
  exact upper r hr ((div_lt_one (by positivity)).mpr hj)

/-- Logarithmic mark bounds from the raw factorial-moment inequalities. The
geometric tail at the zero saddle follows by continuity from positive radii. -/
theorem saddle_envelope {n j k m : ℕ} {v : ℝ} (hn : 1≤n) (hj : 1≤j)
    (hkj : k*j≤n) (hm : m≤n)
    (growth : 16*(n:ℝ)*(1+log ((n:ℝ)+2))^2 ≤ (j:ℝ)^2)
    (r : ℝ) (saddle : r*exp r=(m:ℝ))
    (lower : (m.bell:ℝ)/(m.factorial:ℝ) ≤ v)
    (upper : ∀ r : ℝ, 0<r → r/((j:ℝ)+1)<1 →
      v*r^m ≤ exp (exp r-1)*((1-r/((j:ℝ)+1))⁻¹)^k) :
    0<v ∧
    (exp r-1-(m:ℝ)*log r)-3*(1+log ((n:ℝ)+2)) ≤ log v ∧
    log v ≤ (exp r-1-(m:ℝ)*log r)+1 := by
  have bellpos : 0 < m.bell := by
    have h := BellLower.pow_le_factorial_mul_bell 1 m
    simp at h
    omega
  have bpos : 0 < (m.bell:ℝ)/(m.factorial:ℝ) := by positivity
  have vpos := bpos.trans_le lower
  have nm : (m:ℝ)≤n := by exact_mod_cast hm
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hj' : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have L1 : 1≤1+log ((n:ℝ)+2) := by linarith [log_nonneg (by linarith : 1≤(n:ℝ)+2)]
  have rpos (nonzero : m≠0) : 0<r :=
    pos_of_mul_pos_left (saddle.symm ▸ (show 0<(m:ℝ) by exact_mod_cast Nat.pos_of_ne_zero nonzero)) (exp_pos r).le
  have bound : r≤log ((m:ℝ)+1) := by
    have aux := mul_le_mul_of_nonneg_right (add_one_le_exp (-r)) (exp_pos r).le
    rw [exp_neg,inv_mul_cancel₀ (exp_ne_zero _)] at aux
    have cmp : exp r ≤ (m:ℝ)+1 := by nlinarith
    simpa only [log_exp] using log_le_log (exp_pos r) cmp
  refine ⟨vpos,?_,?_⟩
  · by_cases zero : m=0
    · subst m
      have r0 : r=0 := by
        have h : r*exp r=0 := by simpa using saddle
        exact (mul_eq_zero.mp h).resolve_right (exp_ne_zero r)
      have one : 1≤v := by simpa using lower
      simp only [r0,exp_zero,Nat.cast_zero,Real.log_zero,mul_zero,sub_self,zero_sub]
      linarith [log_nonneg one]
    · have pm := rpos zero
      have lb := BellLower.saddle_lower m (by omega) r pm saddle
      have mono := log_le_log bpos lower
      have logmn : log ((m:ℝ)+2)≤log ((n:ℝ)+2) := log_le_log (by positivity) (by linarith)
      linarith
  · by_cases zero : m=0
    · subst m
      have r0 : r=0 := by
        have h : r*exp r=0 := by simpa using saddle
        exact (mul_eq_zero.mp h).resolve_right (exp_ne_zero r)
      have one := endpoint j k (v:=v) (fun a ha hu => by simpa using upper a ha hu)
      simpa [r0] using (show log v ≤ 1 by linarith [log_le_log vpos one,log_one])
    · have hr : 0<r := rpos zero
      have rL : r≤1+log ((n:ℝ)+2) := by
        have u : log ((m:ℝ)+1)≤log ((n:ℝ)+2) := log_le_log (by positivity) (by linarith)
        linarith
      have kjn : (k:ℝ)*(j:ℝ)≤n := by exact_mod_cast hkj
      have small : r/((j:ℝ)+1)<1 := by
        apply (div_lt_one (by positivity)).mpr
        have lpos : 0≤1+log ((n:ℝ)+2) := by linarith
        have grow1 := mul_le_mul_of_nonneg_right hn' (sq_nonneg (1+log ((n:ℝ)+2)))
        nlinarith [sq_nonneg (j - (1+log ((n:ℝ)+2)))]
      have up := log_le_log (mul_pos vpos (pow_pos hr m)) (upper r hr small)
      have tpos : 0<1-r/((j:ℝ)+1) := by linarith
      rw [log_mul vpos.ne' (pow_ne_zero _ hr.ne'), log_pow,
        log_mul (exp_ne_zero _) (pow_ne_zero _ (inv_ne_zero tpos.ne')),
        log_exp, log_pow, log_inv] at up
      have penalty := log_tail hn' hj' (show 0≤(k:ℝ) by positivity) kjn L1 hr.le rL growth
      linarith

end MarkedEnvelope

namespace MarkedEnvelope
open Real Polynomial

/-- Fixed-number-of-marks estimate directly on the registered big-block
polynomial, retaining the coefficient scale used in the curvature argument. -/
theorem registered (j : ℕ) (a : ℕ → ℕ → ℝ)
    (nn : ∀ k n, 0 ≤ a k n)
    (step : ∀ k n : ℕ, ((k:ℝ)+1)*a (k+1) n = ∑ s ∈ Finset.Icc j n, a k (n-s)/(s.factorial:ℝ))
    (base : ∀ n, a 0 n=(n.bell:ℝ)/(n.factorial:ℝ))
    (coeff : ∀ n k, (taylor 1 (OMA.S_mo_462360.T n j)).coeff k=a k n*(n.factorial:ℝ))
    (n k : ℕ) (hn : 1≤n) (hj : 1≤j) (hk : k≤n/j)
    (growth : 16*(n:ℝ)*(1+log ((n:ℝ)+2))^2 ≤ (j:ℝ)^2) (r : ℝ) (saddle : r*exp r=((n-k*j:ℕ):ℝ)) :
    let v := (taylor 1 (OMA.S_mo_462360.T n j)).coeff k *
      ((k.factorial:ℝ)*(j.factorial:ℝ)^k/(n.factorial:ℝ))
    0<v ∧
    (exp r-1-((n-k*j:ℕ):ℝ)*log r)-3*(1+log ((n:ℝ)+2)) ≤ log v ∧
    log v ≤ (exp r-1-((n-k*j:ℕ):ℝ)*log r)+1 := by
  let m := n-k*j
  have hkj := (Nat.le_div_iff_mul_le (by omega : 0<j)).mp hk
  have split : k*j+m=n := by dsimp [m]; omega
  let v := a k n * (k.factorial:ℝ) * (j.factorial:ℝ)^k
  have hv : (taylor 1 (OMA.S_mo_462360.T n j)).coeff k *
      ((k.factorial:ℝ)*(j.factorial:ℝ)^k/(n.factorial:ℝ)) = v := by
    rw [coeff n k]
    dsimp [v]
    field_simp
  dsimp only
  rw [hv]
  have both := MarkedBounds.estimates nn step k m
  apply saddle_envelope (m:=m) hn hj hkj (Nat.sub_le ..) growth r saddle
  · have low := both.1
    rwa [split, base] at low
  · intro r hr hu
    have envelope (b : ℕ) : a 0 b * r^b ≤ exp (exp r-1) := by
      rw [base]
      exact BellUpper.coefficient_le r hr.le b
    have up := both.2 hr hu envelope
    rwa [split] at up

end MarkedEnvelope

/-! Finite support and real translation for the registered big-block polynomial. -/
namespace BigBlockNative
open Finset Polynomial OMA.S_mo_462360

theorem blocks_size_bound {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) (j : ℕ) :
    j*(P.parts.filter fun b => j ≤ b.card).card ≤ s.card := by
  let L := P.parts.filter fun b => j ≤ b.card
  calc
    _ = ∑ _ ∈ L, j := by simp [L,mul_comm]
    _ ≤ ∑ b ∈ L, b.card := sum_le_sum fun b h => (mem_filter.mp h).2
    _ ≤ ∑ b ∈ P.parts, b.card := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := P.sum_card_parts

theorem degree_bound (n j : ℕ) (hj : 1 ≤ j) : (T n j).natDegree ≤ n/j := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro P _
  rw [natDegree_X_pow]
  apply (Nat.le_div_iff_mul_le (by omega : 0<j)).2
  simpa [Nat.mul_comm] using blocks_size_bound P j

theorem shifted_degree_bound (n j : ℕ) (hj : 1 ≤ j) :
    (taylor 1 (T n j)).natDegree ≤ n/j :=
  (natDegree_taylor _ _).trans_le (degree_bound n j hj)

/-- The shifted polynomial has a root z−1 for every original root z.
A zero polynomial contributes an empty multiset of roots. -/
theorem of_shifted_real {p : ℝ[X]}
    (allReal : ∀ z ∈ ((taylor 1 p).map (algebraMap ℝ ℂ)).roots, z.im=0) :
    ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im=0 := by
  intro z hz
  by_cases hp : p=0
  · simp [hp] at hz
  have hn : p.map (algebraMap ℝ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hp
  have sh : ((taylor 1 p).map (algebraMap ℝ ℂ)) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective]
    exact fun h => hp ((taylor_eq_zero 1 p).mp h)
  have hy := (mem_roots hn).1 hz
  have hy' : z-1 ∈ ((taylor 1 p).map (algebraMap ℝ ℂ)).roots := by
    apply (mem_roots sh).2
    change (((taylor 1 p).map (algebraMap ℝ ℂ)).eval (z-1)) = 0
    simpa [map_taylor,taylor_eval] using hy
  simpa using allReal _ hy'

theorem native_of_shifted {n j : ℕ}
    (shifted : ∀ z ∈ ((taylor 1 (T n j)).map (algebraMap ℝ ℂ)).roots, z.im=0) :
    ∀ z ∈ ((T n j).map (algebraMap ℝ ℂ)).roots, z.im=0 :=
  of_shifted_real shifted

end BigBlockNative

namespace RawSeparation
open Polynomial Real

private theorem factorial_weight_convex (n j : ℕ) (w : ℕ → ℝ)
    (weight : ∀ k, w k=(k.factorial:ℝ)*(j.factorial:ℝ)^k/(n.factorial:ℝ)) (k : ℕ) :
    (w (k+1))^2 ≤ w k * w (k+2) := by
  have next (i : ℕ) : w (i+1)=((i:ℝ)+1)*(j.factorial:ℝ)*w i := by
    simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  rw [next (k+1),next]
  push_cast
  nlinarith only [show 0≤((k:ℝ)+1)*(j.factorial:ℝ)^2*(w k)^2 by positivity]

/-- A two-sided estimate of the normalized coefficient logarithms, together
with the curvature of their exponent, forces separation of the original
coefficient ratios. The finite set includes rows with zero unused elements. -/
theorem separated_of_envelope {n j : ℕ} (hn : 0<n) (hj : 0<j)
    (large : 16*(n:ℝ)*((1+log ((n:ℝ)+2)))^2 ≤ (j:ℝ)^2)
    (c F w : ℕ → ℝ) (weight : ∀ k, w k=(k.factorial:ℝ)*(j.factorial:ℝ)^k/(n.factorial:ℝ))
    (positive : ∀ k ≤ n/j, 0<c k)
    (lo : ∀ k ≤ n/j, F (n-k*j)-3*(1+log ((n:ℝ)+2)) ≤ log (c k*w k))
    (hi : ∀ k ≤ n/j, log (c k*w k) ≤ F (n-k*j)+1)
    (curve : ∀ m, j ≤ m → m+j ≤ n → (j:ℝ)^2/((n:ℝ)*(1+log ((n:ℝ)+2))) ≤ 2*F m-F (m-j)-F (m+j))
    (i : ℕ) (id : i+2 ≤ n/j) :
    (((n/j+1 : ℕ):ℝ)^2) * (c i*c (i+2)) ≤ c (i+1)^2 := by
  have w_pos (k : ℕ) : 0<w k := by rw [weight]; positivity
  let m := n-(i+1)*j
  have bound := (Nat.le_div_iff_mul_le hj).mp id
  have b' : i*j+j+j ≤ n := by simpa [Nat.add_mul,Nat.two_mul,Nat.add_assoc] using bound
  have jm : j ≤ m := by dsimp [m]; rw [Nat.succ_mul]; omega
  have mn : m+j ≤ n := by dsimp [m]; rw [Nat.succ_mul]; omega
  have below : n-(i+2)*j=m-j := by dsimp [m]; simp only [Nat.succ_mul]; omega
  have above : n-i*j=m+j := by dsimp [m]; rw [Nat.succ_mul]; omega
  have use := curve m jm mn
  have low := lo (i+1) (by omega)
  have first := hi i (by omega)
  have last := hi (i+2) id
  rw [below] at last
  rw [above] at first
  change F m-3*(1+log ((n:ℝ)+2)) ≤ _ at low
  let Q : ℝ := (n/j+1:ℕ)
  have qp : 0 < Q := by dsimp [Q]; positivity
  have lnpos : 1 ≤ (1+log ((n:ℝ)+2)) := by
    have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ) ≤ n+2)
    linarith
  have dsmall : n/j≤n := Nat.div_le_self _ _
  have small : log Q ≤ (1+log ((n:ℝ)+2)) := by
    have cmp : Q ≤ (n:ℝ)+2 := by dsimp [Q]; push_cast; exact_mod_cast (by omega : n/j+1≤n+2)
    have := Real.log_le_log qp cmp
    linarith
  have gap : 16*(1+log ((n:ℝ)+2)) ≤ (j:ℝ)^2/((n:ℝ)*(1+log ((n:ℝ)+2))) := by
    have positiveN : (0:ℝ)<n := by exact_mod_cast hn
    rw [le_div_iff₀ (mul_pos positiveN (by linarith))]
    nlinarith only [large]
  let v (k : ℕ) := c k*w k
  have vp (k : ℕ) (kd : k≤n/j) : 0<v k := mul_pos (positive k kd) (w_pos _)
  have hlog : 2*log Q + (log (v i)+log (v (i+2))) ≤ 2*log (v (i+1)) := by
    dsimp [v]
    linarith only [gap,use,lnpos,small,low,first,last]
  have comp : Q^2*(v i*v (i+2)) ≤ (v (i+1))^2 := by
    apply (Real.log_le_log_iff (mul_pos (sq_pos_of_pos qp) (mul_pos (vp i (by omega)) (vp _ id)))
      (sq_pos_of_pos (vp _ (by omega)))).mp
    simpa only [Real.log_mul (pow_ne_zero _ qp.ne') (mul_ne_zero (vp i (by omega)).ne' (vp _ id).ne'),
      Real.log_mul (vp i (by omega)).ne' (vp _ id).ne',Real.log_pow,Nat.cast_ofNat] using hlog
  have cancel : 0<w i*w (i+2) := mul_pos (w_pos _) (w_pos _)
  apply (mul_le_mul_iff_left₀ cancel).mp
  calc
    _ = Q^2*(v i*v (i+2)) := by dsimp [v,Q]; ring
    _ ≤ _ := comp
    _ ≤ w i*w (i+2)*c (i+1)^2 := by
      dsimp [v]
      rw [mul_pow,mul_comm (c (i+1)^2)]
      exact mul_le_mul_of_nonneg_right (factorial_weight_convex n j w weight i) (sq_nonneg _)
    _ = _ := mul_comm _ _

/-- The native complex-root formulation follows from the separated positive
coefficient inequalities, including the constant-polynomial case. -/
theorem all_real_of_ratio (p : ℝ[X]) (d : ℕ) (degree : p.natDegree ≤ d)
    (positive : ∀ k≤d, 0<p.coeff k)
    (ratio : ∀ i, i+2 ≤ d → ((d+1:ℕ):ℝ)^2 * (p.coeff i*p.coeff (i+2)) ≤ p.coeff (i+1)^2) :
    ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im=0 := by
  by_cases hd : 1≤d
  · obtain ⟨r,_,inc,signs⟩ := SeparatedCoefficients.separated_signs hd positive ratio
    apply SignRoots.real_roots_of_radii degree r inc
    intro i h
    simpa only [Polynomial.eval_eq_sum_range' (by omega : p.natDegree<d+1)] using signs i h
  · have eq : d=0 := by omega
    subst d
    apply SignRoots.real_roots_of_radii degree (fun _ => 0) (by simp)
    simpa [Polynomial.coeff_zero_eq_eval_zero] using positive 0 (by decide)

end RawSeparation

/-! Reassemble the coefficient estimates at a common choice of saddle radii. -/
namespace ThresholdZeros
open Real Polynomial OMA.S_mo_462360

theorem native_of_saddle (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j)
    (growth : 16*(n:ℝ)*(1+log ((n:ℝ)+2))^2 ≤ (j:ℝ)^2)
    (W : ℝ → ℝ)
    (env : ∀ k ≤ n/j,
      let m : ℝ := (n-k*j:ℕ)
      let v := (taylor 1 (T n j)).coeff k * ((k.factorial:ℝ)*(j.factorial:ℝ)^k/(n.factorial:ℝ))
      let f := exp (W m)-1-m*log (W m)
      0<v ∧ f-3*(1+log ((n:ℝ)+2))≤log v ∧ log v≤f+1)
    (curve : ∀ {N m J : ℝ}, 0<J → J ≤ m → m+J ≤ N →
      J^2/(N*(1+log (N+2))) ≤ 2*(exp (W m)-1-m*log (W m))
          - (exp (W (m-J))-1-(m-J)*log (W (m-J)))
          - (exp (W (m+J))-1-(m+J)*log (W (m+J)))) :
    ∀ z ∈ ((T n j).map (algebraMap ℝ ℂ)).roots, z.im=0 := by
  let p := taylor 1 (T n j)
  let F (m : ℕ) := exp (W m)-1-(m:ℝ)*log (W m)
  let w (k : ℕ) : ℝ := (k.factorial:ℝ)*(j.factorial:ℝ)^k/(n.factorial:ℝ)
  have weight_pos (k : ℕ) : 0<w k := by dsimp [w]; positivity
  have pos (k : ℕ) (hk : k≤n/j) : 0 < p.coeff k :=
    (mul_pos_iff_of_pos_right (weight_pos k)).mp (env k hk).1
  apply BigBlockNative.native_of_shifted
  apply RawSeparation.all_real_of_ratio p (n/j) (BigBlockNative.shifted_degree_bound n j hj) pos
  apply RawSeparation.separated_of_envelope (by omega) (by omega) growth _ F w (fun _ => rfl) pos
    (fun k hk => (env k hk).2.1) (fun k hk => (env k hk).2.2)
  intro m jm mn
  have h := curve (J:=(j:ℝ)) (m:=(m:ℝ)) (N:=(n:ℝ))
    (by exact_mod_cast (by omega : 0<j)) (by exact_mod_cast jm) (by exact_mod_cast mn)
  simpa only [F,Nat.cast_sub jm,Nat.cast_add] using h

end ThresholdZeros

namespace ThresholdZeros
open Real Polynomial OMA.S_mo_462360

/-- The original polynomial has only real zeros throughout the large-threshold range. -/
theorem native_large (n j : ℕ) (hj : 1 ≤ j)
    (growth : 16*(n:ℝ)*(1+log ((n:ℝ)+2))^2 ≤ (j:ℝ)^2) :
    ∀ z ∈ ((T n j).map (algebraMap ℝ ℂ)).roots, z.im=0 := by
  by_cases hn : 1 ≤ n
  · obtain ⟨W,at_saddle,curvature⟩ := RawSaddle.exists_radius_curvature
    obtain ⟨a,nn,step,base,coeff⟩ := BigBlockMoments.coefficient_system j hj
    apply native_of_saddle n j hn hj growth W _ curvature
    intro k hk
    exact MarkedEnvelope.registered j a nn step base coeff n k hn hj hk growth
      (W (n-k*j:ℕ)) (at_saddle ((n-k*j:ℕ):ℝ) (by positivity)).2.1
  · have eq : n=0 := by omega
    subst n
    have deg := BigBlockNative.degree_bound 0 j hj
    have h : (T 0 j).natDegree=0 := by simpa using deg
    rw [eq_C_of_natDegree_eq_zero h]
    simp

end ThresholdZeros

namespace BigBlockResidual
open Finset Polynomial OMA.S_mo_462360

theorem real_of_quadratic (A B C : ℝ) (D : 4*A*C ≤ B^2) {z : ℂ}
    (h : A ≠ 0 ∨ B ≠ 0) (hz : (A:ℂ)*z^2+(B:ℂ)*z+C=0) : z.im=0 := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hr hi
  by_contra nz
  have lin : 2*A*z.re+B = 0 := by
    have prod : (2*A*z.re+B)*z.im=0 := by linarith only [hi]
    exact (mul_eq_zero.mp prod).resolve_right nz
  have nonzero : A ≠ 0 := by rintro rfl; simp_all
  have contradicts : 0 < (2*A*z.im)^2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nonzero) nz)
  nlinarith only [mul_eq_zero_of_left lin (2*A*z.re+B), mul_eq_zero_of_right (4*A) hr, D, contradicts]

/-- On the quadratic range the integer inequality gives the discriminant,
and below that range the second factorial moment is zero. -/
theorem quadratic_from_test (n j : ℕ) (hj : 1 ≤ j) (hn : n < 3*j)
    (test : 2*j ≤ n →
      let one (m : ℕ) := ∑ r ∈ Finset.Icc j m, m.choose r * (m-r).bell
      let two := ∑ r ∈ Finset.Icc j n, n.choose r * one (n-r)
      2*n.bell*two ≤ (one n)^2) :
    ∀ z ∈ ((T n j).map (algebraMap ℝ ℂ)).roots, z.im=0 := by
  obtain ⟨v,vzero,vs,coeff⟩ := BigBlockMoments.integer_system j hj
  let one (m : ℕ) := ∑ r ∈ Finset.Icc j m, m.choose r * (m-r).bell
  have v1 (m : ℕ) : v 1 m = one m := by simp only [one,vs 0 m,vzero]
  have v2 : v 2 n = ∑ r ∈ Finset.Icc j n, n.choose r * one (n-r) := by
    simp only [vs 1 n, v1]
  have ti : 2*n.bell*v 2 n ≤ (v 1 n)^2 := by
    rw [v1,v2]
    by_cases h : 2*j≤n
    · exact test h
    · have zero : ∀ r ∈ Finset.Icc j n, n.choose r * one (n-r)=0 := by
        intro r hr
        have a := (Finset.mem_Icc.mp hr).1
        simp [one, Finset.Icc_eq_empty_of_lt (by omega : n-r < j)]
      rw [Finset.sum_eq_zero zero]
      simp
  apply BigBlockNative.of_shifted_real
  set p := taylor 1 (T n j) with ep
  have z0 : p.coeff 0=n.bell := by simpa only [Nat.factorial_zero,Nat.cast_one,one_mul,vzero] using coeff n 0
  have z1 : p.coeff 1=v 1 n := by simpa only [Nat.factorial_one,Nat.cast_one,one_mul] using coeff n 1
  have z2 : 2*p.coeff 2=v 2 n := by simpa using coeff n 2
  have t : 2*(n.bell:ℝ)*(v 2 n:ℝ) ≤ (v 1 n:ℝ)^2 := by exact_mod_cast ti
  have D : 4*p.coeff 2*p.coeff 0 ≤ p.coeff 1^2 := by
    rw [z0,z1]
    rw [←z2] at t
    linarith only [t]
  have div : n/j ≤ 2 := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0<j)).mpr hn
    omega
  have deg := (BigBlockNative.shifted_degree_bound n j hj).trans div
  intro z hz
  have nz : p.map (algebraMap ℝ ℂ) ≠ 0 := by rintro h; simp [h] at hz
  have eq := (mem_roots nz).mp hz
  change (p.map (algebraMap ℝ ℂ)).eval z=0 at eq
  rw [eval_eq_sum_range' (n:=3) (by
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; exact Nat.lt_succ_of_le deg)] at eq
  have q : (p.coeff 2:ℂ)*z^2+(p.coeff 1:ℂ)*z+p.coeff 0=0 := by
    simpa [Finset.sum_range_succ,add_assoc,add_comm,add_left_comm] using eq
  by_cases active : p.coeff 2 ≠ 0 ∨ p.coeff 1 ≠ 0
  · exact real_of_quadratic _ _ _ D active q
  · push Not at active
    rw [active.1,active.2,z0] at q
    have hh : 0 < n.bell := by
      have h := Fintype.card_pos (α := Finpartition (univ : Finset (Fin n)))
      simpa [BigBlockMoments.card_partitions] using h
    have ht : (0:ℂ) ≠ (n.bell:ℂ) := by exact_mod_cast (Nat.ne_of_lt hh)
    exact False.elim (ht (by simpa using q.symm))

end BigBlockResidual

/-! A finite search rectangle for the quadratic branch of MO 462360.
The threshold 5808 is 48·11². The inequality log (17426)<10 provides the
initial scale, while log u ≤ u−1 propagates it to all larger indices. -/

namespace QuadraticCutoff
open Real

private theorem log_base : log 17426 ≤ 10 := by
  apply (log_le_iff_le_exp (by norm_num)).2
  have base : (2.7:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) base 10
  rw [exp_one_pow] at h
  norm_num at h ⊢
  linarith

/-- Once j reaches 5808, all n up to 3j satisfy the large-threshold bound. -/
theorem large {j n : ℝ} (hj : 5808 ≤ j) (hn : 0 ≤ n) (small : n ≤ 3*j) :
    16*n*(1+log (n+2))^2 ≤ j^2 := by
  let t := sqrt (j/5808)
  have jt : t^2=j/5808 := sq_sqrt (by positivity)
  have tpos : 0 < t := sqrt_pos.mpr (by positivity)
  have t1 : 1 ≤ t := by nlinarith only [jt,hj,tpos]
  have nj : n+2 ≤ 17426*t^2 := by nlinarith only [small,jt,hj]
  have lg : log (n+2) ≤ log 17426+2*log t := by
    have L := log_le_log (by positivity) nj
    rwa [log_mul (by norm_num) (pow_ne_zero _ tpos.ne'),log_pow] at L
  have lo := log_le_sub_one_of_pos tpos
  have hi : 1+log (n+2) ≤ 11*t := by linarith only [lg,log_base,lo,t1]
  have pos : 0 ≤ 1+log (n+2) := by linarith only [log_nonneg (by linarith : 1≤n+2)]
  have sq := pow_le_pow_left₀ pos hi 2
  calc
    _ ≤ 16*(3*j)*(11*t)^2 := mul_le_mul (by linarith) sq (sq_nonneg _) (by positivity)
    _ = j^2 := by nlinarith only [congrArg (fun x:ℝ => x*j) jt]

/-- The complementary quadratic range has fewer than 5808 possible thresholds,
and every remaining ground set has size at most 17420. -/
theorem residual_cutoff {j n : ℕ} (quadratic : n < 3*j)
    (small : (j:ℝ)^2 < 16*(n:ℝ)*(1+log ((n:ℝ)+2))^2) : j < 5808 ∧ n ≤ 17420 := by
  have bound : j < 5808 := by
    by_contra! wide
    have W : (5808:ℝ) ≤ j := by exact_mod_cast wide
    have N : (n:ℝ) ≤ 3*(j:ℝ) := by exact_mod_cast quadratic.le
    exact small.not_ge (large W (by positivity) N)
  exact ⟨bound,by omega⟩

end QuadraticCutoff

namespace BellShape
open Finset
/- Log-concavity of the normalized Bell numbers and the central quadratic bound. -/
set_option maxHeartbeats 1250000 in
theorem bell_central {j : ℕ} (hj : 3 ≤ j) :
    2*(2*j).bell ≤ (2*j).choose j * j.bell^2 := by
  revert j
  let b (n : ℕ) : ℚ := (n.bell:ℚ) / n.factorial
  let c (k : ℕ) : ℚ := ((k-1).factorial:ℚ)⁻¹
  let a (n i : ℕ) : ℚ := if i≤n then b (n-i) else 0

  have bell_pos (n : ℕ) : 0<n.bell := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.bell_succ]
      have h := Finset.single_le_sum (s:=Finset.Iic n)
        (f:=fun i => n.choose i*(n-i).bell) (fun i _ => Nat.zero_le _) (a:=0) (by simp)
      simp at h
      omega

  have b_pos (n : ℕ) : 0 < b n := by
    dsimp only [b]
    have := bell_pos n
    positivity

  have total_next (n : ℕ) :
      ∑ i ∈ range (n+1), c (i+1)*a n i = (n+1)*b (n+1) := by
    have fac : (n.factorial:ℚ)≠0 := by positivity
    apply (mul_left_inj' fac).mp
    rw [Finset.sum_mul]
    calc
      ∑ i ∈ range (n+1), c (i+1)*a n i*n.factorial =
          ∑ i ∈ range (n+1), (n.choose i:ℚ)*(n-i).bell := by
        apply sum_congr rfl
        intro i hi
        have le : i≤n := by simpa [Nat.lt_succ_iff] using mem_range.mp hi
        have eq : (n.choose i:ℚ)*i.factorial*(n-i).factorial=n.factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
        simp only [a,if_pos le,b,c,Nat.add_sub_cancel]
        rw [←eq]
        field_simp
      _ = (n+1)*b (n+1)*n.factorial := by
        dsimp only [b]
        rw [Nat.bell_succ,←Nat.range_succ_eq_Iic,Nat.factorial_succ]
        push_cast
        field_simp

  have total (n : ℕ) :
      ∑ i ∈ range (n+1), c i*a n i = (n+1)*b n := by
    cases n with
    | zero => simp [a,b,c]
    | succ n =>
      rw [Finset.sum_range_succ']
      have eq : ∑ i ∈ range (n+1), c (i+1)*a (n+1) (i+1) =
          ∑ i ∈ range (n+1), c (i+1)*a n i := by simp [a]
      rw [eq,total_next]
      simp [a,c]
      ring

  have compare_sum (S : Finset ℕ) (c d u v : ℕ→ℚ)
      (h : ∀i∈S, ∀j∈S, 0 ≤ (d i*c j-c i*d j)*(u i*v j-v i*u j)) :
      (∑i∈S,c i*u i)*(∑i∈S,d i*v i) ≤ (∑i∈S,d i*u i)*(∑i∈S,c i*v i) := by
    have pos : 0 ≤ ∑i∈S,∑j∈S, (d i*c j-c i*d j)*(u i*v j-v i*u j) :=
      sum_nonneg fun i hi => sum_nonneg fun j hj => h i hi j hj
    have expand (i j : ℕ) :
        (d i*c j-c i*d j)*(u i*v j-v i*u j) =
          (d i*u i)*(c j*v j) - (c i*u i)*(d j*v j) +
          (c i*v i)*(d j*u j) - (d i*v i)*(c j*u j) := by ring
    simp only [expand,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul] at pos
    linarith only [pos]

  have c_order {i j : ℕ} (le : i≤j) : c i*c (j+1) ≤ c (i+1)*c j := by
    have pos (i : ℕ) : 0<c i := by dsimp only [c]; positivity
    have step (i : ℕ) : c (i+1) = c i / max (i:ℚ) 1 := by
      cases i with
      | zero => norm_num [c]
      | succ i =>
        rw [max_eq_left (by norm_cast; omega : (1:ℚ) ≤ ((i+1:ℕ):ℚ))]
        simp only [c,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        rw [mul_inv_rev,div_eq_mul_inv]
    rw [step i,step j]
    have mn : max (i:ℚ) 1 ≤ max (j:ℚ) 1 := max_le_max_right 1 (by exact_mod_cast le)
    have pi : 0 < max (i:ℚ) 1 := lt_max_of_lt_right (by norm_num)
    have pj : 0 < max (j:ℚ) 1 := lt_max_of_lt_right (by norm_num)
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (pos i).le (pos j).le) (sub_nonneg.mpr mn)]

  have a_order {n i j : ℕ} (le : i≤j)
      (ih : ∀m, m<n → b (m+2)/b (m+1) ≤ b (m+1)/b m) :
      a (n+1) i*a n j ≤ a n i*a (n+1) j := by
    by_cases hj : j≤n
    · have hi : i≤n := le.trans hj
      have ant (x y : ℕ) (xy : x≤y) (yn : y≤n) :
          b (y+1)/b y ≤ b (x+1)/b x := by
        induction y with
        | zero =>
          have eq : x=0 := by omega
          simp [eq]
        | succ y h =>
          by_cases eq : x=y+1
          · subst x; rfl
          · exact (ih y (by omega)).trans (h (by omega) (by omega))
      have comp := (div_le_div_iff₀ (b_pos _) (b_pos _)).mp
        (ant (n-j) (n-i) (by omega) (by omega))
      simp [a,hi,hj,show i≤n+1 by omega,show j≤n+1 by omega,
        show n+1-i=n-i+1 by omega,show n+1-j=n-j+1 by omega,mul_comm] at *
      exact comp
    · have nonneg (k l : ℕ) : 0≤a k l := by dsimp only [a]; split <;> simp [le_of_lt (b_pos _)]
      rw [show a n j=0 by simp [a,hj],mul_zero]
      exact mul_nonneg (nonneg _ _) (nonneg _ _)

  have ratio_step (n : ℕ) : b (n+2)/b (n+1) ≤ b (n+1)/b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have term {i j : ℕ} (ij : i≤j) :
          0 ≤ (c (i+1)*c j-c i*c (j+1))*(a n i*a (n+1) j-a (n+1) i*a n j) :=
        mul_nonneg (sub_nonneg.mpr (c_order ij)) (sub_nonneg.mpr (a_order ij ih))
      have comp := compare_sum (range (n+2)) c (fun i => c (i+1)) (a n) (a (n+1)) (by
        intro i _ j _
        rcases le_total i j with pos|neg
        · exact term pos
        · nlinarith only [term neg])
      have prev (f : ℕ→ℚ) : ∑ i ∈ range (n+2), f i*a n i = ∑ i ∈ range (n+1), f i*a n i := by
        rw [sum_range_succ]
        simp [a]
      rw [prev c,prev (fun i=>c (i+1)),total n,total (n+1),total_next n,total_next (n+1)] at comp
      apply (div_le_div_iff₀ (b_pos _) (b_pos _)).mpr
      push_cast at comp
      have h : 0 < ((n:ℚ)+1)*((n:ℚ)+1+1) := by positivity
      apply (mul_le_mul_iff_right₀ h).mp
      nlinarith only [comp]

  have ratio_antitone : Antitone fun n => b (n+1)/b n :=
    antitone_nat_of_succ_le ratio_step

  have separation_step (d j : ℕ) :
      b (d+2*(j+1))/b (d+j+1)^2 ≤ b (d+2*j)/b (d+j)^2 := by
    have h (u v : ℕ) (uv : u≤v) :=
      (div_le_div_iff₀ (b_pos _) (b_pos _)).mp (ratio_antitone uv)
    have h1 := h (d+j) (d+2*j) (by omega)
    have h2 := h (d+j) (d+2*j+1) (by omega)
    have combo := mul_le_mul h1 h2 (mul_nonneg (b_pos _).le (b_pos _).le) (mul_nonneg (b_pos _).le (b_pos _).le)
    apply (div_le_div_iff₀ (sq_pos_of_pos (b_pos _)) (sq_pos_of_pos (b_pos _))).mpr
    apply (mul_le_mul_iff_of_pos_left (b_pos (d+2*j+1))).mp
    rw [show d+2*(j+1)=d+2*j+1+1 by omega]
    nlinarith only [combo]

  have separation_antitone (d : ℕ) :
      Antitone fun j => b (d+2*j)/b (d+j)^2 := antitone_nat_of_succ_le (separation_step d)

  have bell_three : Nat.bell 3=5 := by
    rw [show 3=2+1 by rfl,Nat.bell_succ,←Nat.range_succ_eq_Iic]
    simp [Finset.sum_range_succ]
  have bell_four : Nat.bell 4=15 := by
    rw [show 4=3+1 by rfl,Nat.bell_succ,←Nat.range_succ_eq_Iic]
    norm_num [Finset.sum_range_succ,bell_three,Nat.choose]
  have bell_five : Nat.bell 5=52 := by
    rw [show 5=4+1 by rfl,Nat.bell_succ,←Nat.range_succ_eq_Iic]
    norm_num [Finset.sum_range_succ,bell_three,bell_four,Nat.choose]
  have bell_six : Nat.bell 6=203 := by
    rw [show 6=5+1 by rfl,Nat.bell_succ,←Nat.range_succ_eq_Iic]
    norm_num [Finset.sum_range_succ,bell_three,bell_four,bell_five,Nat.choose]

  have twice_separation {j : ℕ} (hj : 3≤j) : 2*b (2*j) ≤ b j^2 := by
    have h0 : b (2*j)/b j^2 ≤ b 6/b 3^2 := by simpa using separation_antitone 0 hj
    have small : b 6/b 3^2 ≤ 1/2 := by norm_num [b,bell_six,bell_three,Nat.factorial]
    have br := (div_le_iff₀ (sq_pos_of_pos (b_pos j))).mp (h0.trans small)
    linarith
  intro j hj
  have h := twice_separation hj
  dsimp only [b] at h
  have eq : (2*j).choose j * j.factorial * j.factorial = (2*j).factorial := by
    simpa [show 2*j-j=j by omega] using Nat.choose_mul_factorial_mul_factorial (n:=2*j) (k:=j) (by omega)
  have hjf : 0 < (j.factorial:ℚ) := by positivity
  have hc : 0 < ((2*j).choose j:ℚ) := by exact_mod_cast Nat.choose_pos (by omega : j≤2*j)
  rw [←eq] at h
  push_cast at h
  field_simp at h
  exact_mod_cast h
end BellShape
namespace DoubleThreshold
open Finset Polynomial OMA.S_mo_462360

/-- The integer quadratic moment test at the sharp boundary `n = 2j`.
There is just one choice of the two marked block sizes. -/
theorem boundary_test {j : ℕ} (hj : 1 ≤ j) :
    let one (m : ℕ) := ∑ r ∈ Icc j m, m.choose r * (m-r).bell
    let two := ∑ r ∈ Icc j (2*j), (2*j).choose r * one (2*j-r)
    2 * (2*j).bell * two ≤ (one (2*j))^2 := by
  let one (m : ℕ) := ∑ r ∈ Icc j m, m.choose r * (m-r).bell
  change 2 * (2*j).bell * (∑ r ∈ Icc j (2*j), (2*j).choose r * one (2*j-r)) ≤ _
  have hjI : j ∈ Icc j (2*j) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have diff : 2*j-j=j := by omega
  have htwo : (∑ r ∈ Icc j (2*j), (2*j).choose r * one (2*j-r)) = (2*j).choose j := by
    rw [sum_eq_single_of_mem j hjI]
    · simp [diff,one]
    · intro r hr ne
      have le := (mem_Icc.mp hr).1
      simp [one,Icc_eq_empty_of_lt (by omega : 2*j-r<j)]
  rw [htwo]
  change 2*(2*j).bell*(2*j).choose j ≤ (one (2*j))^2
  by_cases large : 3 ≤ j
  · have h := BellShape.bell_central large
    have lower : (2*j).choose j * j.bell ≤ one (2*j) := by
      simpa [one,diff] using single_le_sum
        (f := fun r => (2*j).choose r * (2*j-r).bell) (fun _ _ => Nat.zero_le _) hjI
    calc
      _ = (2*j).choose j * (2*(2*j).bell) := by ring
      _ ≤ (2*j).choose j * ((2*j).choose j * j.bell^2) := Nat.mul_le_mul_left _ h
      _ = ((2*j).choose j * j.bell)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left lower 2
  · dsimp [one]
    rcases (by omega : j=1 ∨ j=2) with rfl|rfl <;> decide +kernel

/-- Every complex root on the quadratic boundary is real, for every positive threshold. -/
theorem roots_real {j : ℕ} (hj : 1 ≤ j) :
    ∀ z ∈ ((T (2*j) j).map (algebraMap ℝ ℂ)).roots, z.im = 0 :=
  BigBlockResidual.quadratic_from_test (2*j) j hj (by omega) (fun _ => boundary_test hj)

end DoubleThreshold

theorem main : H1 → H2 → type_of% @OMA.S_mo_462360.main := by
  intro quadratic higher n j hj
  by_cases large : 16*(n:ℝ)*(1+Real.log ((n:ℝ)+2))^2 ≤ (j:ℝ)^2
  · exact ThresholdZeros.native_large n j hj large
  have tight := lt_of_not_ge large
  by_cases many : 3*j ≤ n
  · exact higher n j hj many tight
  by_cases edge : n=2*j
  · subst n
    exact DoubleThreshold.roots_real hj
  apply BigBlockResidual.quadratic_from_test n j hj (by omega)
  intro two
  exact quadratic n j hj (QuadraticCutoff.residual_cutoff (by omega) tight).1 (by omega) (by omega)

end OMA.R_mo_462360_R1
