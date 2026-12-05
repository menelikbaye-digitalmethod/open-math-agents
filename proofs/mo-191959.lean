import OMAStatements.S_mo_191959
import Mathlib

namespace MO191959Proof

section LatticeGroup

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

omit [IsOrderedAddMonoid E] in
private lemma abs_le_of_le_of_neg_le {a b : E} (h1 : a ≤ b) (h2 : -a ≤ b) : |a| ≤ b :=
  sup_le h1 h2

private lemma abs_sub_eq_add_of_inf_eq_zero {u v : E}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ⊓ v = 0) :
    |u - v| = u + v := by
  apply le_antisymm
  · apply abs_le_of_le_of_neg_le
    · rw [sub_eq_add_neg]
      exact add_le_add_right (neg_le_self hv) u
    · rw [neg_sub, sub_eq_add_neg, add_comm v (-u)]
      exact add_le_add_left (neg_le_self hu) v
  · have h_sum : u + v = u ⊔ v := by
      have h := inf_add_sup u v
      rw [huv, zero_add] at h
      exact h.symm
    rw [h_sum]
    apply sup_le
    · have hu_eq : u = 0 ⊔ (u - v) := by
        calc
          u = u - 0 := (sub_zero u).symm
          _ = u - (u ⊓ v) := by rw [huv]
          _ = (u - u) ⊔ (u - v) := sub_inf u v u
          _ = 0 ⊔ (u - v) := by rw [sub_self]
      nth_rw 1 [hu_eq]
      exact sup_le (abs_nonneg (u - v)) (le_abs_self (u - v))
    · have hv_eq : v = (v - u) ⊔ 0 := by
        calc
          v = v - 0 := (sub_zero v).symm
          _ = v - (u ⊓ v) := by rw [huv]
          _ = (v - u) ⊔ (v - v) := sub_inf u v v
          _ = (v - u) ⊔ 0 := by rw [sub_self]
      nth_rw 1 [hv_eq]
      have hvu : v - u = -(u - v) := (neg_sub u v).symm
      rw [hvu]
      exact sup_le (neg_le_abs (u - v)) (abs_nonneg (u - v))

private lemma abs_add_eq_add_of_abs_inf_eq_zero {x y : E} (h : |x| ⊓ |y| = 0) :
    |x + y| = |x| + |y| := by
  apply le_antisymm (abs_add_le x y)
  rw [← abs_sub_eq_add_of_inf_eq_zero (abs_nonneg x) (abs_nonneg y) h]
  apply abs_le_of_le_of_neg_le
  · have h2 : |x| ≤ |x + y| + |y| := by
      calc
        |x| = |(x + y) + (-y)| := by simp
        _ ≤ |x + y| + |-y| := abs_add_le (x + y) (-y)
        _ = |x + y| + |y| := by rw [abs_neg]
    exact sub_le_iff_le_add.mpr h2
  · rw [neg_sub]
    have h1 : |y| ≤ |x + y| + |x| := by
      calc
        |y| = |(x + y) + (-x)| := by simp
        _ ≤ |x + y| + |-x| := abs_add_le (x + y) (-x)
        _ = |x + y| + |x| := by rw [abs_neg]
    exact sub_le_iff_le_add.mpr h1

private lemma abs_sub_eq_add_of_abs_inf_eq_zero {x y : E} (h : |x| ⊓ |y| = 0) :
    |x - y| = |x| + |y| := by
  rw [sub_eq_add_neg, abs_add_eq_add_of_abs_inf_eq_zero (by simpa [abs_neg] using h), abs_neg]

private lemma neg_sup_zero_inf_sup_zero (b : E) :
    ((-b) ⊔ 0) ⊓ (b ⊔ 0) = 0 := by
  have h1 : ((-b) ⊔ 0) + (b ⊔ 0) = ((-b) ⊔ 0) ⊔ (b ⊔ 0) := by
    calc
      ((-b) ⊔ 0) + (b ⊔ 0) = (-b + (b ⊔ 0)) ⊔ (0 + (b ⊔ 0)) := sup_add (-b) 0 (b ⊔ 0)
      _ = ((-b + b) ⊔ (-b + 0)) ⊔ (b ⊔ 0) := by rw [add_sup, zero_add]
      _ = (0 ⊔ (-b)) ⊔ (b ⊔ 0) := by rw [neg_add_cancel, add_zero]
      _ = ((-b) ⊔ 0) ⊔ (b ⊔ 0) := by rw [sup_comm 0 (-b)]
  have h2 := inf_add_sup ((-b) ⊔ 0) (b ⊔ 0)
  rw [h1] at h2
  have h3 : ((-b) ⊔ 0) ⊓ (b ⊔ 0) + ((-b) ⊔ 0 ⊔ (b ⊔ 0)) = 0 + ((-b) ⊔ 0 ⊔ (b ⊔ 0)) := by
    rw [h2, zero_add]
  exact add_right_cancel h3

private lemma inf_add_eq_zero_of_inf_eq_zero {a b c : E}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hac : a ⊓ c = 0) (hbc : b ⊓ c = 0) :
    (a + b) ⊓ c = 0 := by
  apply le_antisymm _ (le_inf (add_nonneg ha hb) hc)
  have h1 : ((a + b) ⊓ c) - a ≤ b := by
    calc
      ((a + b) ⊓ c) - a ≤ (a + b) - a := sub_le_sub_right inf_le_left a
      _ = b := add_sub_cancel_left a b
  have h2 : ((a + b) ⊓ c) - a ≤ c := by
    calc
      ((a + b) ⊓ c) - a ≤ c - a := sub_le_sub_right inf_le_right a
      _ ≤ c := sub_le_self c ha
  have h3 : ((a + b) ⊓ c) - a ≤ 0 := by
    calc
      ((a + b) ⊓ c) - a ≤ b ⊓ c := le_inf h1 h2
      _ = 0 := hbc
  have h4 : (a + b) ⊓ c ≤ a := sub_nonpos.mp h3
  calc
    (a + b) ⊓ c ≤ a ⊓ c := le_inf h4 inf_le_right
    _ = 0 := hac

private lemma inf_sum_eq_zero {ι : Type*} (s : Finset ι) (f : ι → E) (c : E)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hc : 0 ≤ c) (hfc : ∀ i ∈ s, f i ⊓ c = 0) :
    (∑ i ∈ s, f i) ⊓ c = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [inf_eq_left.mpr hc]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    have hfac : f a ⊓ c = 0 := hfc a (Finset.mem_insert_self a s)
    have hfsc : (∑ i ∈ s, f i) ⊓ c = 0 :=
      ih hfs (fun i hi => hfc i (Finset.mem_insert_of_mem hi))
    exact inf_add_eq_zero_of_inf_eq_zero hfa hsum_nonneg hc hfac hfsc

private lemma sum_inf_sum_eq_zero {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → E) (g : κ → E)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ j ∈ t, 0 ≤ g j)
    (hfg : ∀ i ∈ s, ∀ j ∈ t, f i ⊓ g j = 0) :
    (∑ i ∈ s, f i) ⊓ (∑ j ∈ t, g j) = 0 := by
  refine inf_sum_eq_zero s f (∑ j ∈ t, g j) hf (Finset.sum_nonneg hg) ?_
  intro i hi
  rw [inf_comm]
  exact inf_sum_eq_zero t g (f i) hg (hf i hi) (fun j hj => by rw [inf_comm]; exact hfg i hi j hj)

private lemma ramp_step_identity (a w : E) (hw : 0 ≤ w) :
    ((a ⊔ 0) ⊓ w) + ((a - w) ⊔ 0) = a ⊔ 0 := by
  have h1 : (a - w) ⊔ 0 = ((a ⊔ 0) ⊔ w) - w := by
    calc
      (a - w) ⊔ 0 = (a - w) ⊔ (w - w) := by rw [sub_self]
      _ = (a ⊔ w) - w := (sup_sub a w w).symm
      _ = (a ⊔ (0 ⊔ w)) - w := by rw [sup_eq_right.mpr hw]
      _ = ((a ⊔ 0) ⊔ w) - w := by rw [sup_assoc]
  rw [h1, ← add_sub_assoc, inf_add_sup, add_sub_cancel_right]

end LatticeGroup

section VectorLattice

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]

private def ramp (x w : E) (N k : ℕ) : E :=
  (((N : ℝ) • x - (k : ℝ) • w) ⊔ 0) ⊓ w

private lemma ramp_nonneg (x w : E) (hw : 0 ≤ w) (N k : ℕ) :
    0 ≤ ramp x w N k :=
  le_inf le_sup_right hw

private lemma ramp_le (x w : E) (N k : ℕ) :
    ramp x w N k ≤ w :=
  inf_le_right

private def tent (x w : E) (N : ℕ) : ℕ → E
  | 0 => w - ramp x w N 0
  | k + 1 => ramp x w N k - ramp x w N (k + 1)

private lemma sum_tent_aux (x w : E) (N m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), tent x w N k = w - ramp x w N m := by
  induction m with
  | zero => simp [tent]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp [tent]

private lemma sum_mul_tent_aux (x w : E) (N m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (k : ℝ) • tent x w N k =
      (∑ j ∈ Finset.range m, ramp x w N j) - (m : ℝ) • ramp x w N m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    change ((∑ j ∈ Finset.range m, ramp x w N j) - (m : ℝ) • ramp x w N m) +
      ((m + 1 : ℕ) : ℝ) • (ramp x w N m - ramp x w N (m + 1)) =
      ((∑ j ∈ Finset.range m, ramp x w N j) + ramp x w N m) -
        ((m + 1 : ℕ) : ℝ) • ramp x w N (m + 1)
    rw [smul_sub]
    have hcoeff : ((m + 1 : ℕ) : ℝ) • ramp x w N m - (m : ℝ) • ramp x w N m = ramp x w N m := by
      rw [← sub_smul]
      push_cast
      simp
    have hfinal : -((m : ℝ) • ramp x w N m) + ((m + 1 : ℕ) : ℝ) • ramp x w N m = ramp x w N m := by
      rw [neg_add_eq_sub]
      exact hcoeff
    calc
      ∑ j ∈ Finset.range m, ramp x w N j - (m : ℝ) • ramp x w N m +
          (((m + 1 : ℕ) : ℝ) • ramp x w N m - ((m + 1 : ℕ) : ℝ) • ramp x w N (m + 1))
        = ∑ j ∈ Finset.range m, ramp x w N j +
            (-((m : ℝ) • ramp x w N m) + ((m + 1 : ℕ) : ℝ) • ramp x w N m) -
            ((m + 1 : ℕ) : ℝ) • ramp x w N (m + 1) := by abel
      _ = ∑ j ∈ Finset.range m, ramp x w N j + ramp x w N m -
            ((m + 1 : ℕ) : ℝ) • ramp x w N (m + 1) := by rw [hfinal]

variable [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]

private lemma ramp_antitone (x w : E) (hw : 0 ≤ w) (N : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ramp x w N k₂ ≤ ramp x w N k₁ := by
  unfold ramp
  apply inf_le_inf_right
  apply sup_le_sup_right
  apply sub_le_sub_left
  exact smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hk) hw

private lemma ramp_eq_zero_at_N (x w : E) (hxw : x ≤ w) (hw : 0 ≤ w) (N : ℕ) :
    ramp x w N N = 0 := by
  unfold ramp
  have h1 : (N : ℝ) • x - (N : ℝ) • w ≤ 0 := by
    rw [sub_nonpos]
    exact smul_le_smul_of_nonneg_left hxw (Nat.cast_nonneg N)
  rw [sup_eq_right.mpr h1, inf_eq_left.mpr hw]

private lemma sum_ramp_add_rem (x w : E) (hx : 0 ≤ x) (hw : 0 ≤ w) (N m : ℕ) :
    (∑ k ∈ Finset.range m, ramp x w N k) + (((N : ℝ) • x - (m : ℝ) • w) ⊔ 0) = (N : ℝ) • x := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_smul, sub_zero, zero_add]
    exact sup_eq_left.mpr (smul_nonneg (Nat.cast_nonneg N) hx)
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hsub : (N : ℝ) • x - ((m + 1 : ℕ) : ℝ) • w = ((N : ℝ) • x - (m : ℝ) • w) - w := by
      push_cast
      rw [add_smul, one_smul, sub_add_eq_sub_sub]
    rw [hsub]
    have hstep := ramp_step_identity ((N : ℝ) • x - (m : ℝ) • w) w hw
    change (∑ k ∈ Finset.range m, ramp x w N k) +
      ((((N : ℝ) • x - (m : ℝ) • w) ⊔ 0) ⊓ w + (((N : ℝ) • x - (m : ℝ) • w) - w) ⊔ 0) = (N : ℝ) • x
    rw [hstep]
    exact ih

private lemma sum_ramp_eq (x w : E) (hx : 0 ≤ x) (hxw : x ≤ w) (hw : 0 ≤ w) (N : ℕ) :
    ∑ k ∈ Finset.range N, ramp x w N k = (N : ℝ) • x := by
  have h := sum_ramp_add_rem x w hx hw N N
  have hle : (N : ℝ) • x - (N : ℝ) • w ≤ 0 :=
    sub_nonpos.mpr (smul_le_smul_of_nonneg_left hxw (Nat.cast_nonneg N))
  rw [sup_eq_right.mpr hle, add_zero] at h
  exact h

omit [IsOrderedModule ℝ E] in
private lemma sub_ramp_inf_ramp_succ (x w : E) (hw : 0 ≤ w) (N j : ℕ) :
    (w - ramp x w N j) ⊓ ramp x w N (j + 1) = 0 := by
  apply le_antisymm _ (le_inf (sub_nonneg.mpr (ramp_le x w N j)) (ramp_nonneg x w hw N (j + 1)))
  set a : E := (N : ℝ) • x - (j : ℝ) • w
  set b : E := a - w
  have h1 : ramp x w N (j + 1) ≤ b ⊔ 0 := by
    have hsub : (N : ℝ) • x - ((j + 1 : ℕ) : ℝ) • w = b := by
      dsimp only [b, a]
      push_cast
      rw [add_smul, one_smul, sub_add_eq_sub_sub]
    change (((N : ℝ) • x - ((j + 1 : ℕ) : ℝ) • w) ⊔ 0) ⊓ w ≤ b ⊔ 0
    rw [hsub]
    exact inf_le_left
  have h2 : w - ramp x w N j ≤ (-b) ⊔ 0 := by
    have hsub : w - a = -b := by
      dsimp only [b]
      rw [neg_sub]
    calc
      w - ramp x w N j = w - ((a ⊔ 0) ⊓ w) := rfl
      _ = (w - (a ⊔ 0)) ⊔ (w - w) := sub_inf (a ⊔ 0) w w
      _ = (w - (a ⊔ 0)) ⊔ 0 := by rw [sub_self]
      _ ≤ (w - a) ⊔ 0 := sup_le_sup_right (sub_le_sub_left le_sup_left w) 0
      _ = (-b) ⊔ 0 := by rw [hsub]
  calc
    (w - ramp x w N j) ⊓ ramp x w N (j + 1) ≤ ((-b) ⊔ 0) ⊓ (b ⊔ 0) := inf_le_inf h2 h1
    _ = 0 := neg_sup_zero_inf_sup_zero b

private lemma tent_nonneg (x w : E) (hw : 0 ≤ w) (N k : ℕ) :
    0 ≤ tent x w N k := by
  cases k with
  | zero => exact sub_nonneg.mpr (ramp_le x w N 0)
  | succ k => exact sub_nonneg.mpr (ramp_antitone x w hw N (Nat.le_succ k))

private lemma sum_tent_eq (x w : E) (hxw : x ≤ w) (hw : 0 ≤ w) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), tent x w N k = w := by
  rw [sum_tent_aux, ramp_eq_zero_at_N x w hxw hw N, sub_zero]

private lemma sum_mul_tent_eq (x w : E) (hx : 0 ≤ x) (hxw : x ≤ w) (hw : 0 ≤ w) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) • tent x w N k = (N : ℝ) • x := by
  rw [sum_mul_tent_aux, ramp_eq_zero_at_N x w hxw hw N, smul_zero, sub_zero]
  exact sum_ramp_eq x w hx hxw hw N

private lemma tent_disjoint (x w : E) (hw : 0 ≤ w) (N : ℕ) {j k : ℕ} (hjk : j + 2 ≤ k) :
    tent x w N j ⊓ tent x w N k = 0 := by
  apply le_antisymm _ (le_inf (tent_nonneg x w hw N j) (tent_nonneg x w hw N k))
  have hj : tent x w N j ≤ w - ramp x w N j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact sub_le_sub_right (ramp_le x w N j) _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk : tent x w N (k' + 1) ≤ ramp x w N (j + 1) := by
    calc
      tent x w N (k' + 1) = ramp x w N k' - ramp x w N (k' + 1) := rfl
      _ ≤ ramp x w N k' := sub_le_self _ (ramp_nonneg x w hw N (k' + 1))
      _ ≤ ramp x w N (j + 1) := ramp_antitone x w hw N (by omega)
  calc
    tent x w N j ⊓ tent x w N (k' + 1) ≤ (w - ramp x w N j) ⊓ ramp x w N (j + 1) :=
      inf_le_inf hj hk
    _ = 0 := sub_ramp_inf_ramp_succ x w hw N j

end VectorLattice

section RealNormedLattice

private lemma norm_le_norm_of_nonneg_le {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] {u v : E} (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖u‖ ≤ ‖v‖ := by
  apply HasSolidNorm.solid
  rw [abs_of_nonneg hu, abs_of_nonneg (hu.trans huv)]
  exact huv

private lemma norm_sum_of_pairwise_disjoint {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E]
    (hDA : OMA.S_mo_191959.IsDisjointAdditive E)
    {ι : Type*} (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, 0 ≤ f i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⊓ f j = 0) :
    ‖∑ i ∈ s, f i‖ = ∑ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    have hinf : f a ⊓ (∑ i ∈ s, f i) = 0 := by
      rw [inf_comm]
      refine inf_sum_eq_zero s f (f a) hfs hfa ?_
      intro i hi
      exact hdisj i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) (fun h => ha (h ▸ hi))
    rw [hDA (f a) (∑ i ∈ s, f i) hfa hsum_nonneg hinf]
    rw [ih hfs (fun i hi j hj hij =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

private lemma mod_shift_ne_zero {k L r : ℕ} (hr : r < L) (hne : k % L ≠ r) :
    (k + L - r) % L ≠ 0 := by
  intro h0
  have hdiv : L ∣ k + L - r := Nat.dvd_of_mod_eq_zero h0
  obtain ⟨q, hq⟩ := hdiv
  have hadd : k + L = L * q + r := by omega
  have hmod : (k + L) % L = (L * q + r) % L := congrArg (· % L) hadd
  rw [Nat.add_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at hmod
  exact hne hmod

private lemma block_sep {k₁ k₂ L r m₁ m₂ : ℕ} (hr : r < L)
    (hk₁ : k₁ % L ≠ r) (hk₂ : k₂ % L ≠ r)
    (hm₁ : (k₁ + L - r) / L = m₁) (hm₂ : (k₂ + L - r) / L = m₂) (hlt : m₁ < m₂) :
    k₁ + 2 ≤ k₂ := by
  have hrem₁_ne : (k₁ + L - r) % L ≠ 0 := mod_shift_ne_zero hr hk₁
  have hrem₂_ne : (k₂ + L - r) % L ≠ 0 := mod_shift_ne_zero hr hk₂
  have hrem₁_lt : (k₁ + L - r) % L < L := Nat.mod_lt _ (by omega)
  have hdm₁ : L * m₁ + (k₁ + L - r) % L = k₁ + L - r := by
    rw [← hm₁]
    exact Nat.div_add_mod (k₁ + L - r) L
  have hdm₂ : L * m₂ + (k₂ + L - r) % L = k₂ + L - r := by
    rw [← hm₂]
    exact Nat.div_add_mod (k₂ + L - r) L
  have hmul : L * (m₁ + 1) ≤ L * m₂ := Nat.mul_le_mul_left L hlt
  have hmul_expand : L * (m₁ + 1) = L * m₁ + L := Nat.mul_succ L m₁
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]

private lemma norm_add_le_approx
    (hDA : OMA.S_mo_191959.IsDisjointAdditive E)
    {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) {L : ℕ} (hL : 2 ≤ L) :
    ‖x‖ + ‖y‖ ≤ ‖x + y‖ + (5 / (L : ℝ)) * ‖x + y‖ := by
  classical
  set w : E := x + y
  have hw : 0 ≤ w := add_nonneg hx hy
  have hxw : x ≤ w := le_add_of_nonneg_right hy
  set N : ℕ := L * L
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    dsimp only [N]
    positivity
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  set d : ℕ → E := tent x w N
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k => tent_nonneg x w hw N k
  have hd_disj : ∀ j k, j + 2 ≤ k → d j ⊓ d k = 0 := fun j k h => tent_disjoint x w hw N h
  set I : Finset ℕ := Finset.range (N + 1)
  have hsum_d : ∑ k ∈ I, d k = w := sum_tent_eq x w hxw hw N
  have hsum_kd : ∑ k ∈ I, (k : ℝ) • d k = (N : ℝ) • x := sum_mul_tent_eq x w hx hxw hw N
  have hsum_Nkd : ∑ k ∈ I, ((N : ℝ) - (k : ℝ)) • d k = (N : ℝ) • y := by
    calc
      ∑ k ∈ I, ((N : ℝ) - (k : ℝ)) • d k
        = ∑ k ∈ I, ((N : ℝ) • d k - (k : ℝ) • d k) := by
          refine Finset.sum_congr rfl fun k _ => sub_smul (N : ℝ) (k : ℝ) (d k)
      _ = (∑ k ∈ I, (N : ℝ) • d k) - ∑ k ∈ I, (k : ℝ) • d k :=
          Finset.sum_sub_distrib (fun k => (N : ℝ) • d k) (fun k => (k : ℝ) • d k)
      _ = (N : ℝ) • (∑ k ∈ I, d k) - (N : ℝ) • x := by rw [← Finset.smul_sum, hsum_kd]
      _ = (N : ℝ) • (x + y) - (N : ℝ) • x := by rw [hsum_d]
      _ = (N : ℝ) • y := by rw [smul_add, add_sub_cancel_left]
  -- Step 1: bound ∑ k ∈ I, ‖d k‖ ≤ 2 * ‖w‖ by splitting even and odd indices
  set Ieven : Finset ℕ := I.filter (fun k => k % 2 = 0)
  set Iodd : Finset ℕ := I.filter (fun k => k % 2 ≠ 0)
  have hsum_even : ∑ k ∈ Ieven, ‖d k‖ ≤ ‖w‖ := by
    rw [← norm_sum_of_pairwise_disjoint hDA Ieven d (fun k _ => hd_nonneg k)]
    · refine norm_le_norm_of_nonneg_le (Finset.sum_nonneg fun k _ => hd_nonneg k) ?_
      rw [← hsum_d]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) (fun k _ _ => hd_nonneg k)
    · intro j hj k hk hne
      have hj' : j % 2 = 0 := (Finset.mem_filter.mp hj).2
      have hk' : k % 2 = 0 := (Finset.mem_filter.mp hk).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hd_disj j k (by omega)
      · rw [inf_comm]; exact hd_disj k j (by omega)
  have hsum_odd : ∑ k ∈ Iodd, ‖d k‖ ≤ ‖w‖ := by
    rw [← norm_sum_of_pairwise_disjoint hDA Iodd d (fun k _ => hd_nonneg k)]
    · refine norm_le_norm_of_nonneg_le (Finset.sum_nonneg fun k _ => hd_nonneg k) ?_
      rw [← hsum_d]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) (fun k _ _ => hd_nonneg k)
    · intro j hj k hk hne
      have hj' : j % 2 ≠ 0 := (Finset.mem_filter.mp hj).2
      have hk' : k % 2 ≠ 0 := (Finset.mem_filter.mp hk).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hd_disj j k (by omega)
      · rw [inf_comm]; exact hd_disj k j (by omega)
  have hsum_all_norm : ∑ k ∈ I, ‖d k‖ ≤ 2 * ‖w‖ := by
    have hpart : ∑ k ∈ Ieven, ‖d k‖ + ∑ k ∈ Iodd, ‖d k‖ = ∑ k ∈ I, ‖d k‖ :=
      Finset.sum_filter_add_sum_filter_not I (fun k => k % 2 = 0) (fun k => ‖d k‖)
    linarith
  -- Step 2: choose residue class r ∈ {0, ..., L - 1} with small norm sum
  set S : ℕ → Finset ℕ := fun r => I.filter (fun k => k % L = r)
  have hsum_mod : ∑ r ∈ Finset.range L, ∑ k ∈ S r, ‖d k‖ = ∑ k ∈ I, ‖d k‖ :=
    Finset.sum_fiberwise_of_maps_to (g := fun k => k % L) (t := Finset.range L)
      (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by omega))) (fun k => ‖d k‖)
  have hex_r : ∃ r ∈ Finset.range L, (L : ℝ) * (∑ k ∈ S r, ‖d k‖) ≤ 2 * ‖w‖ := by
    by_contra hcontra
    push Not at hcontra
    have hlt : ∑ r ∈ Finset.range L, (2 * ‖w‖) <
        ∑ r ∈ Finset.range L, (L : ℝ) * (∑ k ∈ S r, ‖d k‖) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hcontra
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, hsum_mod] at hlt
    have hle : (L : ℝ) * (∑ k ∈ I, ‖d k‖) ≤ (L : ℝ) * (2 * ‖w‖) :=
      mul_le_mul_of_nonneg_left hsum_all_norm (le_of_lt hL_pos)
    linarith
  obtain ⟨r, hr_mem, hr_bound⟩ := hex_r
  have hr_lt : r < L := Finset.mem_range.mp hr_mem
  set B : E := ∑ k ∈ S r, d k
  have hB_norm : ‖B‖ ≤ (2 / (L : ℝ)) * ‖w‖ := by
    have h1 : ‖B‖ ≤ ∑ k ∈ S r, ‖d k‖ := norm_sum_le (S r) d
    have h2 : ∑ k ∈ S r, ‖d k‖ ≤ (2 / (L : ℝ)) * ‖w‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL_pos]
      linarith
    exact h1.trans h2
  -- Step 3: partition R = I \ S r into pairwise disjoint blocks J m
  set R : Finset ℕ := I.filter (fun k => k % L ≠ r)
  set J : ℕ → Finset ℕ := fun m => R.filter (fun k => (k + L - r) / L = m)
  set G : ℕ → E := fun m => ∑ k ∈ J m, d k
  have hG_nonneg : ∀ m, 0 ≤ G m := fun m => Finset.sum_nonneg fun k _ => hd_nonneg k
  have hR_maps : ∀ k ∈ R, (k + L - r) / L ∈ Finset.range (L + 2) := by
    intro k hk
    have hkI : k < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    rw [Finset.mem_range]
    have hN_def : N = L * L := rfl
    have hbound : k + L - r < (L + 2) * L := by
      have : L * L + L < (L + 2) * L := by nlinarith
      omega
    exact Nat.div_lt_of_lt_mul (by linarith)
  have hG_sum_eq : ∑ m ∈ Finset.range (L + 2), G m = ∑ k ∈ R, d k :=
    Finset.sum_fiberwise_of_maps_to hR_maps d
  have hG_disj : ∀ m₁ ∈ Finset.range (L + 2), ∀ m₂ ∈ Finset.range (L + 2),
      m₁ ≠ m₂ → G m₁ ⊓ G m₂ = 0 := by
    intro m₁ _ m₂ _ hne
    refine sum_inf_sum_eq_zero (J m₁) (J m₂) d d
      (fun k _ => hd_nonneg k) (fun k _ => hd_nonneg k) ?_
    intro k₁ hk₁ k₂ hk₂
    have hk₁R : k₁ % L ≠ r := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).1).2
    have hk₂R : k₂ % L ≠ r := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).2
    have hm₁ : (k₁ + L - r) / L = m₁ := (Finset.mem_filter.mp hk₁).2
    have hm₂ : (k₂ + L - r) / L = m₂ := (Finset.mem_filter.mp hk₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hd_disj k₁ k₂ (block_sep hr_lt hk₁R hk₂R hm₁ hm₂ hlt)
    · rw [inf_comm]; exact hd_disj k₂ k₁ (block_sep hr_lt hk₂R hk₁R hm₂ hm₁ hgt)
  have hG_norm_sum : ∑ m ∈ Finset.range (L + 2), ‖G m‖ ≤ ‖w‖ := by
    rw [← norm_sum_of_pairwise_disjoint hDA (Finset.range (L + 2)) G (fun m _ => hG_nonneg m) hG_disj]
    rw [hG_sum_eq]
    refine norm_le_norm_of_nonneg_le (Finset.sum_nonneg fun k _ => hd_nonneg k) ?_
    rw [← hsum_d]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) (fun k _ _ => hd_nonneg k)
  -- Step 4: approximate x and y on each block by α m and 1 - α m
  set α : ℕ → ℝ := fun m =>
    max 0 (min 1 ((((m : ℝ) * (L : ℝ) + (r : ℝ) - (L : ℝ)) / (N : ℝ))))
  have hα_nonneg : ∀ m, 0 ≤ α m := fun m => le_max_left _ _
  have hα_le_one : ∀ m, α m ≤ 1 := fun m => max_le zero_le_one (min_le_left _ _)
  have hα_bounds : ∀ m, ∀ k ∈ J m,
      α m ≤ (k : ℝ) / (N : ℝ) ∧ (k : ℝ) / (N : ℝ) ≤ α m + 1 / (L : ℝ) := by
    intro m k hk
    have hkI : k < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hkI
    have hm : (k + L - r) / L = m := (Finset.mem_filter.mp hk).2
    have hlow_nat : m * L ≤ k + L - r := by
      have hdiv := Nat.div_mul_le_self (k + L - r) L
      rw [hm] at hdiv
      exact hdiv
    have hhigh_nat : k + L - r < (m + 1) * L := by
      have hdiv := Nat.lt_div_mul_add (a := k + L - r) (b := L) (by omega)
      rw [hm] at hdiv
      linarith
    have hlow : (m : ℝ) * (L : ℝ) + (r : ℝ) - (L : ℝ) ≤ (k : ℝ) := by
      have h2 : m * L + r ≤ k + L := by omega
      have h3 : ((m * L + r : ℕ) : ℝ) ≤ ((k + L : ℕ) : ℝ) := Nat.cast_le.mpr h2
      push_cast at h3
      linarith
    have hhigh : (k : ℝ) ≤ (m : ℝ) * (L : ℝ) + (r : ℝ) := by
      have h2 : k + L < (m + 1) * L + r := by omega
      have h3 : ((k + L : ℕ) : ℝ) ≤ (((m + 1) * L + r : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt h2)
      push_cast at h3
      linarith
    set t : ℝ := ((m : ℝ) * (L : ℝ) + (r : ℝ) - (L : ℝ)) / (N : ℝ)
    have ht_le : t ≤ (k : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hlow (le_of_lt hN_pos)
    have hk_le_t : (k : ℝ) / (N : ℝ) ≤ t + 1 / (L : ℝ) := by
      have hN_cast : (N : ℝ) = (L : ℝ) * (L : ℝ) := by dsimp only [N]; push_cast; rfl
      have h1 : t + 1 / (L : ℝ) = ((m : ℝ) * (L : ℝ) + (r : ℝ)) / (N : ℝ) := by
        dsimp only [t]
        rw [hN_cast]
        field_simp
        ring
      rw [h1]
      exact div_le_div_of_nonneg_right hhigh (le_of_lt hN_pos)
    have hk_nonneg : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hN_pos)
    have hk_le_one : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hk_le_N
    have hmin_eq : min 1 t = t := min_eq_right (ht_le.trans hk_le_one)
    constructor
    · dsimp only [α]
      rw [hmin_eq]
      exact max_le hk_nonneg ht_le
    · dsimp only [α]
      rw [hmin_eq]
      linarith [le_max_right 0 t]
  -- Step 5: upper bounds on x and y in the lattice order
  have hx_repr : x = ∑ k ∈ I, ((k : ℝ) / (N : ℝ)) • d k := by
    calc
      x = (N : ℝ)⁻¹ • ((N : ℝ) • x) := by rw [inv_smul_smul₀ hN_ne]
      _ = (N : ℝ)⁻¹ • (∑ k ∈ I, (k : ℝ) • d k) := by rw [hsum_kd]
      _ = ∑ k ∈ I, (N : ℝ)⁻¹ • ((k : ℝ) • d k) := Finset.smul_sum
      _ = ∑ k ∈ I, ((k : ℝ) / (N : ℝ)) • d k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, div_eq_inv_mul]
  have hy_repr : y = ∑ k ∈ I, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • d k := by
    calc
      y = (N : ℝ)⁻¹ • ((N : ℝ) • y) := by rw [inv_smul_smul₀ hN_ne]
      _ = (N : ℝ)⁻¹ • (∑ k ∈ I, ((N : ℝ) - (k : ℝ)) • d k) := by rw [hsum_Nkd]
      _ = ∑ k ∈ I, (N : ℝ)⁻¹ • (((N : ℝ) - (k : ℝ)) • d k) := Finset.smul_sum
      _ = ∑ k ∈ I, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • d k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, div_eq_inv_mul]
  have hx_le : x ≤ B + (∑ m ∈ Finset.range (L + 2), α m • G m) + (1 / (L : ℝ)) • w := by
    rw [hx_repr]
    have hsplit : ∑ k ∈ I, ((k : ℝ) / (N : ℝ)) • d k =
        (∑ k ∈ S r, ((k : ℝ) / (N : ℝ)) • d k) + ∑ k ∈ R, ((k : ℝ) / (N : ℝ)) • d k :=
      (Finset.sum_filter_add_sum_filter_not I (fun k => k % L = r) _).symm
    rw [hsplit]
    have hS_le : ∑ k ∈ S r, ((k : ℝ) / (N : ℝ)) • d k ≤ B := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkI : k < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hle1 : (k : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp hkI)
      simpa [one_smul] using smul_le_smul_of_nonneg_right hle1 (hd_nonneg k)
    have hR_le : ∑ k ∈ R, ((k : ℝ) / (N : ℝ)) • d k ≤
        (∑ m ∈ Finset.range (L + 2), α m • G m) + (1 / (L : ℝ)) • w := by
      rw [← Finset.sum_fiberwise_of_maps_to hR_maps (fun k => ((k : ℝ) / (N : ℝ)) • d k)]
      have hblock : ∑ m ∈ Finset.range (L + 2), ∑ k ∈ J m, ((k : ℝ) / (N : ℝ)) • d k ≤
          ∑ m ∈ Finset.range (L + 2), (α m • G m + (1 / (L : ℝ)) • G m) := by
        refine Finset.sum_le_sum fun m _ => ?_
        calc
          ∑ k ∈ J m, ((k : ℝ) / (N : ℝ)) • d k
            ≤ ∑ k ∈ J m, (α m + 1 / (L : ℝ)) • d k := by
              refine Finset.sum_le_sum fun k hk =>
                smul_le_smul_of_nonneg_right (hα_bounds m k hk).2 (hd_nonneg k)
          _ = (α m + 1 / (L : ℝ)) • G m := (Finset.smul_sum).symm
          _ = α m • G m + (1 / (L : ℝ)) • G m := add_smul _ _ _
      refine hblock.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.smul_sum]
      refine add_le_add le_rfl ?_
      refine smul_le_smul_of_nonneg_left ?_ (by positivity)
      rw [hG_sum_eq, ← hsum_d]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ I) (fun k _ _ => hd_nonneg k)
    rw [add_assoc]
    exact add_le_add hS_le hR_le
  have hy_le : y ≤ B + ∑ m ∈ Finset.range (L + 2), (1 - α m) • G m := by
    rw [hy_repr]
    have hsplit : ∑ k ∈ I, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • d k =
        (∑ k ∈ S r, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • d k) +
          ∑ k ∈ R, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • d k :=
      (Finset.sum_filter_add_sum_filter_not I (fun k => k % L = r) _).symm
    rw [hsplit]
    have hS_le : ∑ k ∈ S r, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • d k ≤ B := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hle1 : ((N : ℝ) - (k : ℝ)) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      simpa [one_smul] using smul_le_smul_of_nonneg_right hle1 (hd_nonneg k)
    have hR_le : ∑ k ∈ R, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • d k ≤
        ∑ m ∈ Finset.range (L + 2), (1 - α m) • G m := by
      rw [← Finset.sum_fiberwise_of_maps_to hR_maps (fun k => (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • d k)]
      refine Finset.sum_le_sum fun m _ => ?_
      calc
        ∑ k ∈ J m, (((N : ℝ) - (k : ℝ)) / (N : ℝ)) • d k
          ≤ ∑ k ∈ J m, (1 - α m) • d k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hcoef : ((N : ℝ) - (k : ℝ)) / (N : ℝ) ≤ 1 - α m := by
              rw [sub_div, div_self hN_ne]
              linarith [(hα_bounds m k hk).1]
            exact smul_le_smul_of_nonneg_right hcoef (hd_nonneg k)
        _ = (1 - α m) • G m := (Finset.smul_sum).symm
    exact add_le_add hS_le hR_le
  -- Step 6: take norms and combine
  have hnorm_x : ‖x‖ ≤ ‖B‖ + (∑ m ∈ Finset.range (L + 2), α m * ‖G m‖) + (1 / (L : ℝ)) * ‖w‖ := by
    calc
      ‖x‖ ≤ ‖B + (∑ m ∈ Finset.range (L + 2), α m • G m) + (1 / (L : ℝ)) • w‖ :=
        norm_le_norm_of_nonneg_le hx hx_le
      _ ≤ ‖B + ∑ m ∈ Finset.range (L + 2), α m • G m‖ + ‖(1 / (L : ℝ)) • w‖ :=
        norm_add_le _ _
      _ ≤ ‖B‖ + ‖∑ m ∈ Finset.range (L + 2), α m • G m‖ + ‖(1 / (L : ℝ)) • w‖ := by
        linarith [norm_add_le B (∑ m ∈ Finset.range (L + 2), α m • G m)]
      _ ≤ ‖B‖ + (∑ m ∈ Finset.range (L + 2), ‖α m • G m‖) + ‖(1 / (L : ℝ)) • w‖ := by
        linarith [norm_sum_le (Finset.range (L + 2)) (fun m => α m • G m)]
      _ = ‖B‖ + (∑ m ∈ Finset.range (L + 2), α m * ‖G m‖) + (1 / (L : ℝ)) * ‖w‖ := by
        have h1 : ∀ m, ‖α m • G m‖ = α m * ‖G m‖ := fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nonneg m)]
        have h2 : ‖(1 / (L : ℝ)) • w‖ = (1 / (L : ℝ)) * ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        simp_rw [h1, h2]
  have hnorm_y : ‖y‖ ≤ ‖B‖ + ∑ m ∈ Finset.range (L + 2), (1 - α m) * ‖G m‖ := by
    calc
      ‖y‖ ≤ ‖B + ∑ m ∈ Finset.range (L + 2), (1 - α m) • G m‖ :=
        norm_le_norm_of_nonneg_le hy hy_le
      _ ≤ ‖B‖ + ‖∑ m ∈ Finset.range (L + 2), (1 - α m) • G m‖ := norm_add_le _ _
      _ ≤ ‖B‖ + ∑ m ∈ Finset.range (L + 2), ‖(1 - α m) • G m‖ := by
        linarith [norm_sum_le (Finset.range (L + 2)) (fun m => (1 - α m) • G m)]
      _ = ‖B‖ + ∑ m ∈ Finset.range (L + 2), (1 - α m) * ‖G m‖ := by
        have h1 : ∀ m, ‖(1 - α m) • G m‖ = (1 - α m) * ‖G m‖ := fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hα_le_one m))]
        simp_rw [h1]
  have hsum_α : (∑ m ∈ Finset.range (L + 2), α m * ‖G m‖) +
      (∑ m ∈ Finset.range (L + 2), (1 - α m) * ‖G m‖) =
      ∑ m ∈ Finset.range (L + 2), ‖G m‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hfinal : ‖x‖ + ‖y‖ ≤ 2 * ‖B‖ + (∑ m ∈ Finset.range (L + 2), ‖G m‖) + (1 / (L : ℝ)) * ‖w‖ := by
    linarith
  have h5 : 2 * ((2 / (L : ℝ)) * ‖w‖) + (1 / (L : ℝ)) * ‖w‖ = (5 / (L : ℝ)) * ‖w‖ := by ring
  linarith

private lemma isALSpace_of_isDisjointAdditive
    (hDA : OMA.S_mo_191959.IsDisjointAdditive E) :
    OMA.S_mo_191959.IsALSpace E := by
  intro x y hx hy
  apply le_antisymm (norm_add_le x y)
  by_contra hlt
  push Not at hlt
  set δ : ℝ := ‖x‖ + ‖y‖ - ‖x + y‖
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (5 * ‖x + y‖ / δ)
  set L : ℕ := max 2 L₀
  have hL2 : 2 ≤ L := le_max_left 2 L₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_gt : 5 * ‖x + y‖ / δ < (L : ℝ) :=
    lt_of_lt_of_le hL₀ (Nat.cast_le.mpr (le_max_right 2 L₀))
  have hmul : 5 * ‖x + y‖ < (L : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hL_gt
    linarith
  have hdiv : (5 / (L : ℝ)) * ‖x + y‖ < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL_pos]
    linarith
  have happrox := norm_add_le_approx hDA hx hy hL2
  linarith

private lemma real_equiv :
    (OMA.S_mo_191959.ConditionJReal E ↔ OMA.S_mo_191959.IsDisjointAdditive E) ∧
    (OMA.S_mo_191959.ConditionJReal E ↔ OMA.S_mo_191959.IsALSpace E) := by
  have hJ_iff_DA : OMA.S_mo_191959.ConditionJReal E ↔ OMA.S_mo_191959.IsDisjointAdditive E := by
    constructor
    · intro hJ x y hx hy hxy
      have habs : |x| ⊓ |y| = 0 := by
        rw [abs_of_nonneg hx, abs_of_nonneg hy]
        exact hxy
      have h1 := hJ x y habs
      have hsub : ‖x - y‖ = ‖x + y‖ := by
        rw [← norm_abs_eq_norm (x - y), ← norm_abs_eq_norm (x + y)]
        rw [abs_sub_eq_add_of_abs_inf_eq_zero habs, abs_add_eq_add_of_abs_inf_eq_zero habs]
      linarith
    · intro hDA x y hxy
      have hadd : ‖x + y‖ = ‖x‖ + ‖y‖ := by
        rw [← norm_abs_eq_norm (x + y), abs_add_eq_add_of_abs_inf_eq_zero hxy]
        rw [hDA |x| |y| (abs_nonneg x) (abs_nonneg y) hxy]
        rw [norm_abs_eq_norm, norm_abs_eq_norm]
      have hsub : ‖x - y‖ = ‖x‖ + ‖y‖ := by
        rw [← norm_abs_eq_norm (x - y), abs_sub_eq_add_of_abs_inf_eq_zero hxy]
        rw [hDA |x| |y| (abs_nonneg x) (abs_nonneg y) hxy]
        rw [norm_abs_eq_norm, norm_abs_eq_norm]
      linarith
  have hDA_iff_AL : OMA.S_mo_191959.IsDisjointAdditive E ↔ OMA.S_mo_191959.IsALSpace E :=
    ⟨isALSpace_of_isDisjointAdditive, fun hAL x y hx hy _ => hAL x y hx hy⟩
  exact ⟨hJ_iff_DA, hJ_iff_DA.trans hDA_iff_AL⟩

end RealNormedLattice

section ComplexNormedLattice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma mod_neg_eq {ofReal : E →ₗ[ℝ] F} {mod : F → E}
    (hC : OMA.S_mo_191959.IsComplexBanachLattice ofReal mod) (w : F) :
    mod (-w) = mod w := by
  have h := hC.mod_smul (-1 : ℂ) w
  simpa using h

private lemma mod_add_eq_add_of_mod_inf_eq_zero {ofReal : E →ₗ[ℝ] F} {mod : F → E}
    (hC : OMA.S_mo_191959.IsComplexBanachLattice ofReal mod) {z w : F}
    (h : mod z ⊓ mod w = 0) :
    mod (z + w) = mod z + mod w := by
  apply le_antisymm (hC.mod_add_le z w)
  rw [← abs_sub_eq_add_of_inf_eq_zero (hC.mod_nonneg z) (hC.mod_nonneg w) h]
  apply abs_le_of_le_of_neg_le
  · have h2 : mod z ≤ mod (z + w) + mod w := by
      calc
        mod z = mod ((z + w) + (-w)) := by simp
        _ ≤ mod (z + w) + mod (-w) := hC.mod_add_le (z + w) (-w)
        _ = mod (z + w) + mod w := by rw [mod_neg_eq hC]
    exact sub_le_iff_le_add.mpr h2
  · rw [neg_sub]
    have h1 : mod w ≤ mod (z + w) + mod z := by
      calc
        mod w = mod ((z + w) + (-z)) := by simp
        _ ≤ mod (z + w) + mod (-z) := hC.mod_add_le (z + w) (-z)
        _ = mod (z + w) + mod z := by rw [mod_neg_eq hC]
    exact sub_le_iff_le_add.mpr h1

private lemma mod_sub_eq_add_of_mod_inf_eq_zero {ofReal : E →ₗ[ℝ] F} {mod : F → E}
    (hC : OMA.S_mo_191959.IsComplexBanachLattice ofReal mod) {z w : F}
    (h : mod z ⊓ mod w = 0) :
    mod (z - w) = mod z + mod w := by
  rw [sub_eq_add_neg,
    mod_add_eq_add_of_mod_inf_eq_zero hC (by rw [mod_neg_eq hC]; exact h),
    mod_neg_eq hC]

private lemma complex_equiv {ofReal : E →ₗ[ℝ] F} {mod : F → E}
    (hC : OMA.S_mo_191959.IsComplexBanachLattice ofReal mod) :
    (OMA.S_mo_191959.ConditionJComplex mod ↔ OMA.S_mo_191959.IsDisjointAdditive E) ∧
    (OMA.S_mo_191959.ConditionJComplex mod ↔ OMA.S_mo_191959.IsALSpace E) := by
  have hJ_iff_DA :
      OMA.S_mo_191959.ConditionJComplex mod ↔ OMA.S_mo_191959.IsDisjointAdditive E := by
    constructor
    · intro hJ x y hx hy hxy
      have hinf : mod (ofReal x) ⊓ mod (ofReal y) = 0 := by
        rw [hC.mod_ofReal, hC.mod_ofReal, abs_of_nonneg hx, abs_of_nonneg hy]
        exact hxy
      have h1 := hJ (ofReal x) (ofReal y) hinf
      have hnx : ‖ofReal x‖ = ‖x‖ := by
        rw [hC.norm_eq_norm_mod, hC.mod_ofReal, norm_abs_eq_norm]
      have hny : ‖ofReal y‖ = ‖y‖ := by
        rw [hC.norm_eq_norm_mod, hC.mod_ofReal, norm_abs_eq_norm]
      have hnadd : ‖ofReal x + ofReal y‖ = ‖x + y‖ := by
        rw [← map_add, hC.norm_eq_norm_mod, hC.mod_ofReal, norm_abs_eq_norm]
      have hnsub : ‖ofReal x - ofReal y‖ = ‖x + y‖ := by
        rw [← map_sub, hC.norm_eq_norm_mod, hC.mod_ofReal,
          abs_sub_eq_add_of_inf_eq_zero hx hy hxy]
      linarith
    · intro hDA z w hzw
      have hadd : ‖z + w‖ = ‖z‖ + ‖w‖ := by
        rw [hC.norm_eq_norm_mod, mod_add_eq_add_of_mod_inf_eq_zero hC hzw]
        rw [hDA (mod z) (mod w) (hC.mod_nonneg z) (hC.mod_nonneg w) hzw]
        rw [← hC.norm_eq_norm_mod, ← hC.norm_eq_norm_mod]
      have hsub : ‖z - w‖ = ‖z‖ + ‖w‖ := by
        rw [hC.norm_eq_norm_mod, mod_sub_eq_add_of_mod_inf_eq_zero hC hzw]
        rw [hDA (mod z) (mod w) (hC.mod_nonneg z) (hC.mod_nonneg w) hzw]
        rw [← hC.norm_eq_norm_mod, ← hC.norm_eq_norm_mod]
      linarith
  have hDA_iff_AL : OMA.S_mo_191959.IsDisjointAdditive E ↔ OMA.S_mo_191959.IsALSpace E :=
    ⟨isALSpace_of_isDisjointAdditive, fun hAL x y hx hy _ => hAL x y hx hy⟩
  exact ⟨hJ_iff_DA, hJ_iff_DA.trans hDA_iff_AL⟩

end ComplexNormedLattice

end MO191959Proof

theorem OMA.solution : type_of% @OMA.S_mo_191959.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ _ _ _ _ _
    exact MO191959Proof.real_equiv
  · intro E F _ _ _ _ _ _ _ _ _ _ ofReal mod hC
    exact MO191959Proof.complex_equiv hC
