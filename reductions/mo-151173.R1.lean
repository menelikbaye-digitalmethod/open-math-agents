import OMAStatements.S_mo_151173
import Mathlib

/-!
# Finite extension criteria for nine signed partition factors

In degree d there is one fresh sign for each divisor k of d between 1 and 9.
Set those signs to zero, and call the resulting integer coefficient b. Their
contributions to degree d are additive and independent. Some choice makes
this coefficient flat precisely when |b| ≤ 1 + the number of these divisors.
When 1 is the only divisor in this range, the condition is |b| ≤ 2.
An explicit table of signs certifies degrees zero through 106 before the
initial shift by nine. Both residual conditions below are necessary as well:
restrict any solution and apply `necessary_drift` to its degree d coefficient.

The two remaining questions concern finite prefixes in the single-sign and
multiple-sign degrees. Either can use a different witness at each horizon.
Compactness of the product of two-point spaces supplies the infinite signing.
-/

namespace OMA.R_mo_151173_R1


namespace PartitionCompactness

/-- A condition determined by finitely many bits specifies a clopen cylinder. -/
theorem finite_coordinate_clopen {ι : Type*} (s : Finset ι) (P : (ι → Bool) → Prop)
    (hloc : ∀ x y, (∀ i ∈ s, x i = y i) → P x → P y) :
    IsClopen {x | P x} := by
  classical
  let cut : (ι → Bool) → (s → Bool) := fun x i => x i
  let extend : (s → Bool) → (ι → Bool) := fun y i => if h : i ∈ s then y ⟨i,h⟩ else false
  have hcut : Continuous cut := continuous_pi fun i => continuous_apply i.val
  have h : {x | P x} = cut ⁻¹' {y | P (extend y)} := by
    ext x
    have e (i : ι) (hi : i ∈ s) : extend (cut x) i = x i := by simp [extend,cut,hi]
    exact ⟨hloc _ _ (fun i hi => (e i hi).symm), hloc _ _ e⟩
  rw [h]
  exact ⟨(isClosed_discrete _).preimage hcut, (isOpen_discrete _).preimage hcut⟩

/-- Every finite prefix can be solved by a different assignment. Compactness
gives one assignment satisfying every finite-coordinate condition. -/
theorem compact_prefix {ι : Type*} (S : ℕ → Finset ι) (P : ℕ → (ι → Bool) → Prop)
    (hloc : ∀ m x y, (∀ i ∈ S m, x i = y i) → P m x → P m y)
    (hfin : ∀ N : ℕ, ∃ x, ∀ m ≤ N, P m x) : ∃ x, ∀ m, P m x := by
  let C (N : ℕ) : Set (ι → Bool) := {x | ∀ m ≤ N, P m x}
  have hclosed (N : ℕ) : IsClosed (C N) := by
    have h : C N = ⋂ m : ℕ, ⋂ (_ : m ≤ N), {x | P m x} := by ext; simp [C]
    rw [h]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      (finite_coordinate_clopen (S m) (P m) (hloc m)).1
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun _ _ h m hm => h m (by omega)) hfin (hclosed 0).isCompact hclosed
  exact ⟨x, fun m => (Set.mem_iInter.mp hx m) m le_rfl⟩

/-- Integer-valued signs with fixed constant terms and constraints depending
only on exponents at most m in factors one through nine. -/
theorem compact_signed_prefix (P : ℕ → (ℕ → ℕ → ℤ) → Prop)
    (hloc : ∀ m a b, (∀ k ∈ Finset.Icc 1 9, ∀ j ≤ m, a k j = b k j) → P m a → P m b)
    (hfin : ∀ N : ℕ, ∃ ε : ℕ → ℕ → ℤ, (∀ k j, ε k j = 1 ∨ ε k j = -1) ∧
      (∀ k, ε k 0 = 1) ∧ ∀ m ≤ N, P m ε) :
    ∃ ε : ℕ → ℕ → ℤ, (∀ k j, ε k j = 1 ∨ ε k j = -1) ∧
      (∀ k, ε k 0 = 1) ∧ ∀ m, P m ε := by
  let signs (x : (ℕ × ℕ) → Bool) (k j : ℕ) : ℤ :=
    if j = 0 then 1 else if x (k,j) then 1 else -1
  let S (m : ℕ) := (Finset.Icc 1 9).product (Finset.range (m+1))
  obtain ⟨x,hx⟩ := compact_prefix S (fun m x => P m (signs x)) (by
    intro m x y e
    apply hloc
    intro k hk j hj
    have he : x (k,j) = y (k,j) := e _ (Finset.mem_product.mpr ⟨hk,Finset.mem_range.mpr (by omega)⟩)
    simp only [signs,he]) (by
    intro N
    obtain ⟨ε,hsgn,hzero,h⟩ := hfin N
    let x : (ℕ × ℕ) → Bool := fun i => decide (ε i.1 i.2 = 1)
    refine ⟨x, fun m hm => hloc m ε (signs x) ?_ (h m hm)⟩
    intro k _ j _
    by_cases hj : j = 0
    · subst j
      simp [signs, hzero]
    · rcases hsgn k j with eq|eq <;> simp [signs, x, hj, eq])
  refine ⟨signs x,?_,fun k => by simp [signs],hx⟩
  intro k j
  by_cases hj : j = 0 <;> cases h : x (k,j) <;> simp [signs,h,hj]
end PartitionCompactness

namespace PartitionNine
open PowerSeries OMA.S_mo_151173

private theorem mul_prefix {m : ℕ} {f g F G : PowerSeries ℤ}
    (hf : ∀ i ≤ m, coeff i f = coeff i F) (hg : ∀ i ≤ m, coeff i g = coeff i G) :
    ∀ i ≤ m, coeff i (f*g) = coeff i (F*G) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have he : d.1+d.2=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  rw [hf d.1 (by omega), hg d.2 (by omega)]

theorem product_prefix {m : ℕ} {f g : ℕ → PowerSeries ℤ} (s : Finset ℕ)
    (h : ∀ k ∈ s, ∀ i ≤ m, coeff i (f k) = coeff i (g k)) :
    ∀ i ≤ m, coeff i (∏ k ∈ s, f k) = coeff i (∏ k ∈ s, g k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    apply mul_prefix (h k (Finset.mem_insert_self k s))
    apply ih
    exact fun j hj => h j (Finset.mem_insert_of_mem hj)

/-- A coefficient of degree m cannot see sign choices of multiplicity greater than m. -/
theorem finite_dependence (m : ℕ) {a b : ℕ → ℕ → ℤ}
    (h : ∀ k ∈ Finset.Icc 1 9, ∀ j ≤ m, a k j = b k j) :
    coeff m (X^9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) =
    coeff m (X^9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (b k)) := by
  apply mul_prefix (fun _ _ => rfl) _ m le_rfl
  apply product_prefix
  intro k hk i hi
  simp only [signedFactor, coeff_mk]
  by_cases hd : k ∣ i
  · simp only [hd, if_true]
    exact h k hk _ ((Nat.div_le_self i k).trans hi)
  · simp [hd]

end PartitionNine

namespace PartitionNine
open PowerSeries OMA.S_mo_151173

private lemma leading_mul (n : ℕ) (f g : PowerSeries ℤ) (h : ∀ i < n, coeff i f = 0) :
    coeff n (f*g) = coeff n f * coeff 0 g := by
  rw [coeff_mul, Finset.sum_eq_single (n,0)]
  · intro d hd hne
    have he : d.1+d.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
    have hlt : d.1 < n := by
      by_contra! hh
      exact hne (Prod.ext (by omega) (by omega))
    simp [h _ hlt]
  · intro hh
    exact (hh (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero n))).elim

/-- Altering only new coefficients in degree d adds their corrections, because
all constant coefficients are one and two new terms cannot fit in degree d. -/
theorem first_fresh {d : ℕ} (f g : ℕ → PowerSeries ℤ) (s : Finset ℕ)
    (hc : ∀ k ∈ s, coeff 0 (f k) = 1 ∧ coeff 0 (g k) = 1)
    (hp : ∀ k ∈ s, ∀ i < d, coeff i (f k)=coeff i (g k)) :
    coeff d (∏ k ∈ s, f k) - coeff d (∏ k ∈ s, g k) = ∑ k ∈ s, (coeff d (f k) - coeff d (g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hs := fun j (hj : j ∈ s) => hc j (Finset.mem_insert_of_mem hj)
    have hp' := fun j (hj : j ∈ s) => hp j (Finset.mem_insert_of_mem hj)
    have hg0 := (hc k (Finset.mem_insert_self k s)).2
    have hf0 : coeff 0 (∏ j ∈ s, f j) = 1 := by
      simp only [coeff_zero_eq_constantCoeff, map_prod]
      exact Finset.prod_eq_one fun j hj => by simpa only [coeff_zero_eq_constantCoeff] using (hs j hj).1
    have le1 : ∀ i < d, coeff i (f k - g k) = 0 := by
      intro i hi
      simp [hp k (Finset.mem_insert_self k s) i hi]
    have le2 : ∀ i < d, coeff i ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) = 0 := by
      intro i hi
      simp only [map_sub,sub_eq_zero]
      apply product_prefix s _ i le_rfl
      exact fun j hj l hl => hp' j hj l (hl.trans_lt hi)
    rw [Finset.prod_insert hk,Finset.prod_insert hk,Finset.sum_insert hk,← map_sub]
    have split : f k * (∏ j ∈ s, f j) - g k * (∏ j ∈ s, g j) =
        (f k - g k)*(∏ j ∈ s, f j) + ((∏ j ∈ s, f j)-(∏ j ∈ s, g j))*g k := by ring
    rw [split,map_add,leading_mul _ _ _ le1,leading_mul _ _ _ le2,hf0,hg0,map_sub,map_sub,ih hs hp']
    ring

end PartitionNine

namespace PartitionNine
open PowerSeries OMA.S_mo_151173

private lemma signed_change (d : ℕ) (a : ℕ → ℕ → ℤ) (v : ℕ → ℤ)
    (k i : ℕ) (hi : i < d) :
    coeff i (signedFactor k fun j => if k*j=d then v k else a k j) = coeff i (signedFactor k (a k)) := by
  simp only [signedFactor, coeff_mk]
  split_ifs with h hm
  · rw [Nat.mul_div_cancel' h] at hm
    omega
  all_goals rfl

/-- For a fixed lower prefix, each divisor indexed between one and nine
contributes one freely selectable sign in the next degree. -/
theorem choices_at_layer {d : ℕ} (hd : 0 < d) (a : ℕ → ℕ → ℤ) (a0 : ∀ k, a k 0=1)
    (v : ℕ → ℤ) :
    coeff d (∏ k ∈ Finset.Icc 1 9, signedFactor k fun j => if k*j=d then v k else a k j) =
    coeff d (∏ k ∈ Finset.Icc 1 9, signedFactor k fun j => if k*j=d then 0 else a k j) +
      ∑ k ∈ (Finset.Icc 1 9).filter (· ∣ d), v k := by
  let s := Finset.Icc 1 9
  let F (w : ℕ → ℤ) (k : ℕ) := signedFactor k fun j => if k*j=d then w k else a k j
  have hc w k : coeff 0 (F w k) = 1 := by simp [F,signedFactor,hd.ne,a0]
  have hp (k : ℕ) (hk : k ∈ s) (i : ℕ) (hi : i < d) : coeff i (F v k) = coeff i (F (fun _=>0) k) :=
    (signed_change d a v k i hi).trans (signed_change d a (fun _ => 0) k i hi).symm
  have e := first_fresh (F v) (F fun _ => 0) s (fun k _ => ⟨hc v k,hc (fun _ => 0) k⟩) hp
  have hterm k : coeff d (F v k) - coeff d (F (fun _=>0) k) = if k∣d then v k else 0 := by
    by_cases h : k ∣ d <;> simp [F,signedFactor,h,Nat.mul_div_cancel']
  simp only [hterm, ← Finset.sum_filter] at e
  exact sub_eq_iff_eq_add'.mp e

/-- The replacement at degree d preserves every smaller coefficient. -/
theorem preserves_lower {d : ℕ} (a : ℕ → ℕ → ℤ) (v : ℕ → ℤ) (i : ℕ) (hi : i < d) :
    coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k fun j => if k*j=d then v k else a k j) =
    coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) := by
  apply product_prefix _ _ i le_rfl
  exact fun k _ j h => signed_change d a v k j (h.trans_lt hi)

end PartitionNine

namespace PartitionNine

/-- Independent unit signs balance an integer precisely up to the number of
available signs plus one. -/
theorem signs_balance_iff (s : Finset ℕ) (b : ℤ) :
    (∃ t : ℕ → ℤ, (∀ k, t k = 1 ∨ t k = -1) ∧ |b + ∑ k ∈ s, t k| ≤ 1) ↔
      |b| ≤ (s.card : ℤ) + 1 := by
  classical
  constructor
  · rintro ⟨t, ht, hb⟩
    have hsum : |∑ k ∈ s, t k| ≤ (s.card : ℤ) := by
      calc
        |∑ k ∈ s, t k| ≤ ∑ k ∈ s, |t k| := Finset.abs_sum_le_sum_abs _ _
        _ = s.card := by simp [show ∀ k, |t k| = 1 from fun k => by rcases ht k with h | h <;> simp [h]]
    have he : b = (b + ∑ k ∈ s, t k) - ∑ k ∈ s, t k := by abel
    calc
      |b| = |(b + ∑ k ∈ s, t k) - ∑ k ∈ s, t k| := congrArg abs he
      _ ≤ |b + ∑ k ∈ s, t k| + |∑ k ∈ s, t k| := abs_sub _ _
      _ ≤ (s.card : ℤ) + 1 := by omega
  · induction s using Finset.induction_on generalizing b with
    | empty =>
      intro hb
      exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simpa using hb⟩
    | @insert k s hk ih =>
      intro hb
      rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one] at hb
      let e : ℤ := if 0 ≤ b then -1 else 1
      have he : e = 1 ∨ e = -1 := by simp only [e]; split <;> simp
      have hsmall : |b + e| ≤ (s.card : ℤ) + 1 := by
        simp only [e]
        rw [abs_le] at hb ⊢
        split <;> omega
      obtain ⟨t, ht, h⟩ := ih (b + e) hsmall
      refine ⟨Function.update t k e, ?_, ?_⟩
      · intro j
        by_cases hj : j = k
        · simpa [hj] using he
        · simpa [Function.update_of_ne hj] using ht j
      · rw [Finset.sum_insert hk, Function.update_self]
        have hu : ∑ j ∈ s, Function.update t k e j = ∑ j ∈ s, t j := by
          apply Finset.sum_congr rfl
          exact fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hk) _ _
        simpa only [hu, ← add_assoc] using h

theorem signs_balance (s : Finset ℕ) (b : ℤ) (h : |b| ≤ (s.card : ℤ) + 1) :
    ∃ t : ℕ → ℤ, (∀ k, t k = 1 ∨ t k = -1) ∧ |b + ∑ k ∈ s, t k| ≤ 1 :=
  (signs_balance_iff s b).mpr h

end PartitionNine

namespace PartitionNine
open PowerSeries OMA.S_mo_151173

/-- A full signing that is flat in degree d necessarily meets the drift bound
there. This makes the divisor-dependent criterion lossless. -/
theorem necessary_drift {d : ℕ} (hd : 0 < d) (a : ℕ → ℕ → ℤ)
    (hs : ∀ k j, a k j = 1 ∨ a k j = -1) (hz : ∀ k, a k 0 = 1)
    (hf : |coeff d (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1) :
    |coeff d (∏ k ∈ Finset.Icc 1 9, signedFactor k fun j => if k*j=d then 0 else a k j)| ≤
      (((Finset.Icc 1 9).filter (· ∣ d)).card : ℤ)+1 := by
  let v (k : ℕ) := a k (d/k)
  have he := choices_at_layer hd a hz v
  have eq (k : ℕ) (hk : k ∈ Finset.Icc 1 9) :
      (fun j => if k*j=d then v k else a k j) = a k := by
    funext j
    split_ifs with hh
    · have hp : 0 < k := (Finset.mem_Icc.mp hk).1
      simp [v, ← hh, Nat.mul_div_cancel_left _ hp]
    · rfl
  have heq := Finset.prod_congr (s₁ := Finset.Icc 1 9) rfl
    (fun k hk => congrArg (signedFactor k) (eq k hk))
  rw [heq] at he
  apply (signs_balance_iff _ _).mp
  refine ⟨v,fun k => hs k _,?_⟩
  rwa [← he]

end PartitionNine

namespace PartitionNine
open PowerSeries OMA.S_mo_151173

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The first 107 unshifted coefficients have a simultaneous signed witness.
The masks record the negative signs in the nine rows starting at multiplicity one. -/
theorem seed106 : ∃ a : ℕ → ℕ → ℤ,
    (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
    ∀ i < 107, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1 := by
  let masks : Array ℕ := #[46029439630534487897943779170531,6560803062808576,13358858240,19623936,922965,59989,6229,469,1973]
  let a (k j : ℕ) : ℤ := if 0 < j ∧ ((masks[k-1]?).getD 0).testBit (j-1) then -1 else 1
  let base := Array.ofFn fun i : Fin 107 => if i.val = 0 then (1 : ℤ) else 0
  let step (k : ℕ) (prev : Array ℤ) : Array ℤ := Array.ofFn fun i : Fin 107 =>
    ∑ d ∈ Finset.range (i.val+1), if k ∣ d then a k (d/k) * (prev[i.val-d]?).getD 0 else 0
  have hcorrect (ks : List ℕ) (i : ℕ) (hi : i < 107) :
      ((ks.foldr step base)[i]?).getD 0 =
        coeff i ((ks.map fun k => signedFactor k (a k)).prod) := by
    induction ks generalizing i with
    | nil => simp [base,hi,coeff_one]
    | cons k ks ih =>
      simp only [List.foldr_cons, step,Array.getElem?_ofFn,hi,dif_pos,Option.getD_some,
        List.map_cons,List.prod_cons,coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [signedFactor,coeff_mk]
      rw [ih (i-d) (by omega)]
      split <;> simp [signedFactor]
  let parts : List ℕ := [1,2,3,4,5,6,7,8,9]
  let history : Array (Array ℤ) := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, -1, 0, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -2, 1, -1, -1, -1, -1, 1, 1, 2, 0, -1, 1, 1, 1, -1, -1, 0, 0, -2, 1, -1, -1, 1, 1, 2, -2, 2, 0, -1, 1, -1, -1, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 1, 1, 2, 1, 1, 0, 0, -1, -1, -2, -2, -2, -1, -1, 1, 1, 2, 2, 3, 2, 2, 0, 0, -2, -2, -3, -3, -3, -1, -1, 1, 1, 3, 3, 4, 2, 2, 0, 0, -2, -4, -4, -3, -3, -1, -1, 1, 3, 5, 6, 2, 2, 2, 0, -2, -4, -5, -5, -6, -1, -1, 1, 3, 6, 4, 7, 5, 3, -2, -2, -5, -5, -8, -6, -3, 0, -2, 4, 4, 9, 7, 6, 2, 0, 0, 0, -8, -8, -7, -5, -2, 2, 0],
    #[1, 0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 2, 2, 2, 1, 0, -1, -2, -3, -3, -3, -2, -1, 1, 2, 4, 4, 4, 3, 2, 0, -2, -4, -4, -5, -4, -3, -1, 1, 3, 4, 5, 4, 4, 2, 1, -2, -3, -4, -4, -4, -3, -2, 0, 1, 3, 3, 4, 3, 3, 3, -1, -1, -2, -3, -3, -5, 0, -2, -2, 2, 2, 4, 1, 4, 2, 1, 1, -3, -1, -4, -3, -2, -3, 1, 2, 4, -1, 2, 3, 2, -1, -4, -1, -2, 1, 2, -1, 2, 2, 3, 1, 0, -3],
    #[1, 0, 0, 0, 0, -1, -1, -1, -1, -1, 1, 1, 2, 2, 3, 1, 1, -1, -2, -4, -3, -4, -2, -1, 2, 2, 5, 4, 5, 2, 2, -2, -2, -5, -4, -6, -2, -3, 1, 1, 5, 3, 6, 3, 4, -1, 1, -4, -2, -6, -2, -5, 0, -2, 3, 0, 5, 1, 5, 0, 4, -2, 2, -2, -1, -5, 0, -5, -1, -4, 5, -2, 3, 3, 6, 1, 3, 1, -1, -5, 2, -8, -4, -5, 0, -2, 3, 5, 7, 6, 5, 1, 0, -5, -7, -11, -4, -4, 2, 7, 6, 8, 8, 5, -2, -4, -7],
    #[1, 0, 0, 0, 1, -1, -1, -1, 0, -2, 0, 0, 2, 0, 3, 1, 3, -1, 1, -3, 0, -5, -1, -4, 2, -3, 4, 0, 7, -1, 6, -2, 5, -6, 2, -8, 3, -9, 3, -7, 8, -6, 9, -4, 12, -7, 10, -8, 10, -13, 8, -13, 8, -15, 11, -13, 13, -12, 18, -11, 19, -12, 18, -15, 16, -21, 12, -22, 11, -25, 19, -18, 18, -14, 33, -11, 25, -11, 26, -24, 13, -31, 6, -37, 9, -29, 21, -10, 34, -1, 40, -3, 28, -18, 9, -38, 0, -36, -1, -27, 14, -8, 27, 4, 30, 4, 26],
    #[1, 0, 0, 1, 1, -1, 0, 0, -1, -2, 0, -1, 0, 0, 2, 1, 3, 1, 2, 0, 1, -3, -1, -3, -1, -4, 1, -1, 3, 0, 5, 1, 5, -1, 3, -3, 2, -6, 0, -5, 2, -6, 4, -2, 6, -3, 8, -2, 7, -5, 6, -6, 3, -9, 5, -10, 4, -7, 8, -7, 12, -4, 11, -3, 12, -10, 9, -10, 1, -18, 9, -17, 2, -7, 18, -7, 22, 5, 21, -4, 18, -20, 2, -25, -9, -35, 6, -17, 13, 3, 41, 6, 39, 5, 21, -23, 5, -43, -12, -42, -5, -32, 23, -9, 40, 11, 53],
    #[1, 0, 1, 1, 2, 0, 2, 0, 1, -2, 1, -3, 1, -3, 3, -2, 6, -1, 8, -1, 9, -4, 8, -7, 7, -11, 8, -12, 11, -12, 16, -11, 21, -12, 24, -15, 26, -21, 26, -26, 28, -32, 32, -34, 38, -37, 46, -39, 53, -44, 59, -50, 62, -59, 67, -69, 71, -76, 79, -83, 91, -87, 102, -90, 114, -100, 123, -110, 124, -128, 131, -145, 135, -154, 151, -157, 175, -154, 198, -154, 214, -176, 214, -203, 201, -242, 203, -257, 218, -252, 265, -236, 308, -227, 329, -250, 328, -303, 300, -349, 289, -389, 310, -382, 360, -361, 423],
    #[1, -1, 0, 1, 1, -1, 1, 1, 0, 0, 1, 0, -1, 0, 1, -1, -1, 0, 0, -1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, -1, 0, 0, 1, 0, 1, -1, -1, 1, 1, 1, 1, 0, 1, 1, 0, -1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0, 0, 1, 0]]
  let row (i : ℕ) := (history[i]?).getD (#[] : Array ℤ)
  have hbase : base = row 0 := by decide +kernel
  have e1 : step 9 (row 0) = row 1 := by decide +kernel
  have e2 : step 8 (row 1) = row 2 := by decide +kernel
  have e3 : step 7 (row 2) = row 3 := by decide +kernel
  have e4 : step 6 (row 3) = row 4 := by decide +kernel
  have e5 : step 5 (row 4) = row 5 := by decide +kernel
  have e6 : step 4 (row 5) = row 6 := by decide +kernel
  have e7 : step 3 (row 6) = row 7 := by decide +kernel
  have e8 : step 2 (row 7) = row 8 := by decide +kernel
  have e9 : step 1 (row 8) = row 9 := by decide +kernel
  have result : parts.foldr step base = row 9 := by
    change step 1 (step 2 (step 3 (step 4 (step 5 (step 6 (step 7 (step 8 (step 9 base)))))))) = _
    rw [hbase,e1,e2,e3,e4,e5,e6,e7,e8,e9]
  have ok : ∀ i : Fin 107, |((row 9)[i.val]?).getD 0| ≤ 1 := by decide +kernel
  refine ⟨a, fun k j => ?_, fun k => by simp [a], fun i hi => ?_⟩
  · unfold a
    split <;> simp
  · have h := ok ⟨i,hi⟩
    change |((row 9)[i]?).getD 0| ≤ 1 at h
    rw [← result, hcorrect _ _ hi] at h
    rwa [show Finset.Icc 1 9 = parts.toFinset by decide, List.prod_toFinset _ (by decide : parts.Nodup)]

end PartitionNine

open PowerSeries OMA.S_mo_151173 PartitionNine

private theorem extend_from_drift {d : ℕ} (hd : 0 < d) (a : ℕ → ℕ → ℤ)
    (hs : ∀ k j, a k j = 1 ∨ a k j = -1) (hz : ∀ k, a k 0 = 1)
    (hf : ∀ i < d, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1)
    (hb : |coeff d (∏ k ∈ Finset.Icc 1 9,
        signedFactor k fun j => if k*j=d then 0 else a k j)| ≤
      (((Finset.Icc 1 9).filter (· ∣ d)).card:ℤ) + 1) :
    ∃ y : ℕ → ℕ → ℤ, (∀ k j, y k j=1 ∨ y k j= -1) ∧ (∀ k, y k 0=1) ∧
      ∀ i < d+1, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (y k))| ≤ 1 := by
  obtain ⟨v, hv, he⟩ := signs_balance _ _ hb
  let y (k j : ℕ) := if k*j=d then v k else a k j
  refine ⟨y, ?_, ?_, ?_⟩
  · intro k j
    dsimp only [y]; split
    · exact hv k
    · exact hs k j
  · intro k; simp [y,hd.ne,hz]
  · intro i hi
    by_cases h : i=d
    · subst i
      rw [show coeff d (∏ k ∈ Finset.Icc 1 9, signedFactor k (y k)) = _ from choices_at_layer hd a hz v]
      exact he
    · rw [show coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (y k)) = _ from preserves_lower a v i (by omega : i < d)]
      exact hf i (by omega)


/-- When the leading factor supplies the only new sign, find an admissible
lower prefix with drift at most two. -/
def H1 : Prop := ∀ d : ℕ, 107 ≤ d → ((Finset.Icc 1 9).filter (· ∣ d)).card = 1 →
  let good := fun a : ℕ → ℕ → ℤ => (∀ k j, a k j = 1 ∨ a k j = -1) ∧
    (∀ k, a k 0 = 1) ∧ ∀ i < d, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1
  (∃ a, good a) → ∃ a, good a ∧
    |coeff d (∏ k ∈ Finset.Icc 1 9, signedFactor k fun j => if k*j=d then 0 else a k j)| ≤ 2


/-- When several factors supply new signs, find a prefix with drift within
the total balancing capacity of the available divisors. -/
def H2 : Prop := ∀ d : ℕ, 107 ≤ d → 1 < ((Finset.Icc 1 9).filter (· ∣ d)).card →
  let good := fun a : ℕ → ℕ → ℤ => (∀ k j, a k j = 1 ∨ a k j = -1) ∧
    (∀ k, a k 0 = 1) ∧ ∀ i < d, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1
  (∃ a, good a) → ∃ a, good a ∧
    |coeff d (∏ k ∈ Finset.Icc 1 9, signedFactor k fun j => if k*j=d then 0 else a k j)| ≤ (((Finset.Icc 1 9).filter (· ∣ d)).card:ℤ)+1


theorem main : H1 → H2 → type_of% @OMA.S_mo_151173.main := by
  intro hsingle hmany
  let Q (i : ℕ) (a : ℕ → ℕ → ℤ) := |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1
  let good (d : ℕ) := ∃ a : ℕ → ℕ → ℤ, (∀ k j, a k j=1 ∨ a k j= -1) ∧ (∀ k, a k 0=1) ∧ ∀ i < d, Q i a
  have seed : good 107 := PartitionNine.seed106
  have step (d : ℕ) (hd : 107 ≤ d) (h : good d) : good (d+1) := by
    let s := (Finset.Icc 1 9).filter (· ∣ d)
    have ho : 1 ∈ s := Finset.mem_filter.mpr ⟨by decide, one_dvd _⟩
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨1,ho⟩
    by_cases hc : s.card = 1
    · obtain ⟨a,⟨hs,hz,hf⟩,hb⟩ := hsingle d hd hc h
      exact extend_from_drift (by omega) a hs hz hf (by
        change _ ≤ (s.card:ℤ)+1
        rw [hc]
        norm_num
        exact hb)
    · obtain ⟨a,⟨hs,hz,hf⟩,hb⟩ := hmany d hd (show 1 < s.card by omega) h
      exact extend_from_drift (by omega) a hs hz hf hb
  have all (n : ℕ) : good (107+n) := by
    induction n with
    | zero => exact seed
    | succ n ih => exact step (107+n) (Nat.le_add_right 107 n) ih
  obtain ⟨a, hs, hz, hf⟩ := PartitionCompactness.compact_signed_prefix Q (by
    intro i a b hab ha
    have he : coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) =
        coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (b k)) := by
      apply product_prefix _ _ i le_rfl
      intro k hk j hj
      simp only [signedFactor, coeff_mk]
      by_cases hd : k ∣ j <;> simp [hd, hab k hk (j/k) ((Nat.div_le_self j k).trans hj)]
    simpa only [Q, ← he] using ha) (by
    intro N
    obtain ⟨y, hs, hz, hh⟩ := all N
    exact ⟨y,hs,hz,fun m hm => hh m (by omega)⟩)
  refine ⟨a,hs,hz,?_⟩
  intro m
  rw [coeff_X_pow_mul']
  split_ifs with h
  · have he := hf (m-9)
    dsimp only [Q] at he
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rw [abs_le] at he
    omega
  · simp

end OMA.R_mo_151173_R1
