import OMAStatements.S_mo_404768

/-!
# A counterexample to Chen's fourth permanent congruence

At p = 3, h = 3 and n = 5 the predicted residues are 6 and 24 modulo 27.
The proof evaluates the original cosine-sign matrices. It applies Ryser's
inclusion-exclusion formula and groups the two corner sums by cardinality.
The Lean proof of Ryser's identity is adapted from the MathProofs development
of that identity.
-/

namespace OMA.S_mo_404768

/-- The same matrix with exact integer comparisons against the two sign changes. -/
def thresholdMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    let s := 2 * (i.val + j.val + 2)
    if s < n + 1 ∨ 3 * (n + 1) < s then 1
    else if s = n + 1 ∨ s = 3 * (n + 1) then 0 else -1

theorem comparisonForm (n : ℕ) : cosineMatrix n = thresholdMatrix n := by
  classical
  ext i j
  let d : ℝ := (n : ℝ) + 1
  let s : ℝ := 2 * ((i.val : ℝ) + j.val + 2)
  let x : ℝ := Real.pi * ((i.val : ℝ) + j.val + 2) / d
  have hd : 0 < d := by positivity
  have pi_pos := Real.pi_pos
  have hxd : x * d = Real.pi * s / 2 := by
    dsimp [x, s]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hs : s < 4 * d := by
    dsimp [s, d]
    linarith
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x < 2 * Real.pi := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [hxd]
    nlinarith [mul_lt_mul_of_pos_left hs pi_pos]
  have lt1 : (2 * (i.val + j.val + 2) < n + 1) ↔ x < Real.pi / 2 := by
    have hl : (2 * (i.val + j.val + 2) < n + 1) ↔ s < d := by
      dsimp [s, d]
      exact_mod_cast (Iff.rfl : (2 * (i.val + j.val + 2) < n + 1) ↔ _)
    rw [hl]
    constructor
    · intro h
      apply (mul_lt_mul_iff_left₀ hd).mp
      rw [hxd]
      nlinarith [mul_lt_mul_of_pos_left h pi_pos]
    · intro h
      have H := mul_lt_mul_of_pos_right h hd
      rw [hxd] at H
      apply (mul_lt_mul_iff_right₀ pi_pos).mp
      nlinarith
  have gt3 : (3 * (n + 1) < 2 * (i.val + j.val + 2)) ↔ Real.pi + Real.pi / 2 < x := by
    have hl : (3 * (n + 1) < 2 * (i.val + j.val + 2)) ↔ 3 * d < s := by
      dsimp [s, d]
      exact_mod_cast (Iff.rfl : (3 * (n + 1) < 2 * (i.val + j.val + 2)) ↔ _)
    rw [hl]
    constructor
    · intro h
      apply (mul_lt_mul_iff_left₀ hd).mp
      rw [hxd]
      nlinarith [mul_lt_mul_of_pos_left h pi_pos]
    · intro h
      have H := mul_lt_mul_of_pos_right h hd
      rw [hxd] at H
      apply (mul_lt_mul_iff_right₀ pi_pos).mp
      nlinarith
  have eq1 : (2 * (i.val + j.val + 2) = n + 1) ↔ x = Real.pi / 2 := by
    have hl : (2 * (i.val + j.val + 2) = n + 1) ↔ s = d := by
      dsimp [s, d]
      exact_mod_cast (Iff.rfl : (2 * (i.val + j.val + 2) = n + 1) ↔ _)
    rw [hl]
    constructor
    · intro h
      apply (mul_left_inj' hd.ne').mp
      rw [hxd, h]
      ring
    · intro h
      rw [h] at hxd
      apply (mul_right_inj' pi_pos.ne').mp
      nlinarith
  have eq3 : (2 * (i.val + j.val + 2) = 3 * (n + 1)) ↔ x = Real.pi + Real.pi / 2 := by
    have hl : (2 * (i.val + j.val + 2) = 3 * (n + 1)) ↔ s = 3 * d := by
      dsimp [s, d]
      exact_mod_cast (Iff.rfl : (2 * (i.val + j.val + 2) = 3 * (n + 1)) ↔ _)
    rw [hl]
    constructor
    · intro h
      apply (mul_left_inj' hd.ne').mp
      rw [hxd, h]
      ring
    · intro h
      rw [h] at hxd
      apply (mul_right_inj' pi_pos.ne').mp
      nlinarith
  change signInt (Real.cos x) =
    (if 2 * (i.val + j.val + 2) < n + 1 ∨ 3 * (n + 1) < 2 * (i.val + j.val + 2) then 1
     else if 2 * (i.val + j.val + 2) = n + 1 ∨ 2 * (i.val + j.val + 2) = 3 * (n + 1)
       then 0 else -1)
  simp only [lt1, gt3, eq1, eq3]
  by_cases b₁ : x < Real.pi / 2
  · have h : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, b₁⟩
    simp [signInt, h, b₁]
  by_cases b₃ : Real.pi + Real.pi / 2 < x
  · have h : 0 < Real.cos x := by
      rw [← Real.cos_two_pi_sub x]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp [signInt, h, b₃]
  by_cases e₁ : x = Real.pi / 2
  · rw [if_neg (fun h => h.elim b₁ b₃), if_pos (Or.inl e₁)]
    simp [signInt, e₁]
  by_cases e₃ : x = Real.pi + Real.pi / 2
  · have h : Real.cos x = 0 := by
      rw [e₃, add_comm, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [if_neg (fun h => h.elim b₁ b₃), if_pos (Or.inr e₃)]
    simp [signInt, h]
  have h : Real.cos x < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by rcases lt_trichotomy x (Real.pi / 2) with h | h | h <;> tauto)
      (by rcases lt_trichotomy x (Real.pi + Real.pi / 2) with h | h | h <;> tauto)
  simp [signInt, b₁, b₃, e₁, e₃, h.ne, not_lt_of_ge h.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem a_five : a 5 = -21 := by
  rw [a, comparisonForm]
  decide +kernel

end OMA.S_mo_404768




namespace OMA.S_mo_404768

open scoped BigOperators
open Finset

def bit (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl

@[simp] theorem bit_true : bit true = 1 := rfl

def chosen {α : Type*} [Fintype α] (e : α → Bool) : ℕ := ∑ i, bit (e i)

theorem chosen_le {m : ℕ} (e : Fin m → Bool) : chosen e ≤ m := by
  unfold chosen
  simpa using
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (f := fun i => bit (e i)) (g := fun _ => 1)
      (fun i _ => by cases e i <;> simp))

theorem chosen_snoc {m : ℕ} (e : Fin m → Bool) (b : Bool) :
    chosen (Fin.snoc (α := fun _ => Bool) e b) = chosen e + bit b := by
  simp [chosen, Fin.sum_univ_castSucc]

def cornerWeight {m : ℕ} (k : ℤ) (e : Fin m → Bool) : ℤ :=
  ∏ i, (-k + 2 * (∑ j : Fin m, if j.val < i.val then (bit (e j) : ℤ) else 0) + bit (e i))

theorem cornerWeight_snoc {m : ℕ} (k : ℤ) (e : Fin m → Bool) (b : Bool) :
    cornerWeight k (Fin.snoc (α := fun _ => Bool) e b) =
      cornerWeight k e * (-k + 2 * (chosen e : ℤ) + bit b) := by
  unfold cornerWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    have h : ¬ m < i.val := by omega
    rw [Fin.sum_univ_castSucc]
    simp [h]
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last,
      lt_irrefl, if_false, add_zero, Fin.is_lt, if_true]
    rw [chosen, Nat.cast_sum]

def cornerCoeff (m : ℕ) (k : ℤ) (r : ℕ) : ℤ :=
  ∑ e : Fin m → Bool, if chosen e = r then cornerWeight k e else 0

theorem cornerCoeff_zero (k : ℤ) (r : ℕ) :
    cornerCoeff 0 k r = if r = 0 then 1 else 0 := by
  have h : ∀ e : Fin 0 → Bool, chosen e = 0 ∧ cornerWeight k e = 1 := by
    intro e
    simp [chosen, cornerWeight]
  simp [cornerCoeff, (h _).1, (h _).2, eq_comm]

theorem cornerCoeff_succ (m : ℕ) (k : ℤ) (r : ℕ) :
    cornerCoeff (m + 1) k r =
      (-k + 2 * (r : ℤ)) * cornerCoeff m k r +
        if r = 0 then 0 else (-k + 2 * (r : ℤ) - 1) * cornerCoeff m k (r - 1) := by
  classical
  have h := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m+1) => Bool))
      (fun b : Bool × (Fin m → Bool) =>
        if chosen (Fin.snoc (α := fun _ => Bool) b.2 b.1) = r then
          cornerWeight k (Fin.snoc (α := fun _ => Bool) b.2 b.1) else 0)
      (fun e : Fin (m+1) → Bool => if chosen e = r then cornerWeight k e else 0)
      (fun _ => rfl)
  rw [cornerCoeff, ← h, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [chosen_snoc, cornerWeight_snoc, bit_true, bit_false, add_zero, Nat.cast_one,
    Nat.cast_zero]
  have h₀ :
      (∑ e : Fin m → Bool,
          if chosen e = r then cornerWeight k e * (-k + 2 * (chosen e : ℤ)) else 0) =
        (-k + 2 * (r : ℤ)) * cornerCoeff m k r := by
    rw [cornerCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs with hc
    · rw [hc, mul_comm]
    · rw [mul_zero]
  have h₁ :
      (∑ e : Fin m → Bool,
          if chosen e + 1 = r then cornerWeight k e * (-k + 2 * (chosen e : ℤ) + 1)
          else 0) =
        if r = 0 then 0 else (-k + 2 * (r : ℤ) - 1) * cornerCoeff m k (r - 1) := by
    by_cases hr : r = 0
    · subst r
      simp
    rw [if_neg hr, cornerCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hc : chosen e + 1 = r
    · rw [if_pos hc, if_pos (show chosen e = r - 1 by omega)]
      have hh : (chosen e : ℤ) + 1 = (r : ℤ) := by exact_mod_cast hc
      rw [← hh]
      ring
    · rw [if_neg hc, if_neg (show ¬chosen e = r - 1 by omega), mul_zero]
  rw [h₀, h₁]
  all_goals ac_rfl

def cornerStep (k : ℤ) (m : ℕ) (old : List ℤ) : List ℤ :=
  (List.range (m + 2)).map fun (r : ℕ) =>
    (-k + 2 * (r : ℤ)) * (old[r]?.getD 0) +
      if r = 0 then 0 else (-k + 2 * (r : ℤ) - 1) * (old[r-1]?.getD 0)

def cornerTable (k : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | m+1 => cornerStep k m (cornerTable k m)

theorem cornerTable_spec (k : ℤ) (m r : ℕ) :
    (cornerTable k m)[r]?.getD 0 = cornerCoeff m k r := by
  induction m generalizing r with
  | zero =>
      rw [cornerCoeff_zero]
      cases r <;> simp [cornerTable]
  | succ m ih =>
      by_cases hr : r < m + 2
      · rw [cornerCoeff_succ, cornerTable]
        simp [cornerStep, hr, ih]
      · have hnil : (cornerTable k (m + 1))[r]? = none := by
          apply List.getElem?_eq_none
          simp [cornerTable, cornerStep]
          omega
        rw [hnil]
        symm
        apply Finset.sum_eq_zero
        intro e _
        have hl := chosen_le e
        exact if_neg (fun (he : chosen e = r) => by omega)


theorem groupCorner {m : ℕ} (F K : ℕ → ℤ) :
    (∑ e : Fin m → Bool, F (chosen e) * cornerWeight (K (chosen e)) e) =
      ∑ r ∈ Finset.range (m + 1), F r * cornerCoeff m (K r) r := by
  have h :
      (∑ r ∈ Finset.range (m + 1), F r * cornerCoeff m (K r) r) =
        ∑ r ∈ Finset.range (m + 1), ∑ e : Fin m → Bool,
          if chosen e = r then F r * cornerWeight (K r) e else 0 := by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [cornerCoeff, Finset.mul_sum, mul_ite]
  rw [h, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  symm
  trans if chosen e = chosen e then F (chosen e) * cornerWeight (K (chosen e)) e else 0
  · exact Finset.sum_eq_single_of_mem (chosen e)
      (by simp only [Finset.mem_range]; exact Nat.lt_succ_of_le (chosen_le e))
      (by intro r _ hr; exact if_neg (Ne.symm hr))
  · rw [if_pos rfl]

end OMA.S_mo_404768




namespace OMA.S_mo_404768.InternalRyser

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {R : Type*} [CommRing R]

/-- Supersets of `T` inside `univ` are in bijection with subsets of `Tᶜ`, via `U ↦ T ∪ U`. -/
theorem superset_filter_eq_image (T : Finset α) :
    (Finset.univ : Finset α).powerset.filter (fun S => T ⊆ S)
      = Tᶜ.powerset.image (fun U => T ∪ U) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.subset_univ,
    true_and]
  constructor
  · intro hTS
    refine ⟨S \ T, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_sdiff] at hx
      simpa using hx.2
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h | h)
        · exact hTS h
        · exact h.1
      · intro hx
        by_cases hT : x ∈ T
        · exact Or.inl hT
        · exact Or.inr ⟨hx, hT⟩
  · rintro ⟨U, -, rfl⟩
    exact Finset.subset_union_left

/-- Mathlib's `sum_powerset_neg_one_pow_card` is stated over `ℤ` only. This is the same identity
over an arbitrary commutative ring, via `Finset.prod_add` with `f = -1`, `g = 1`. -/
theorem sum_powerset_neg_one_pow_card_ring (s : Finset α) :
    ∑ U ∈ s.powerset, (-1 : R) ^ U.card = if s = ∅ then 1 else 0 := by
  classical
  have h := Finset.prod_add (fun _ : α => (-1 : R)) (fun _ : α => (1 : R)) s
  simp only [Finset.prod_const, mul_one, neg_add_cancel, one_pow] at h
  rw [← h]
  by_cases hs : s = ∅
  · simp [hs]
  · rw [if_neg hs]
    have hc : s.card ≠ 0 := by simpa [Finset.card_eq_zero] using hs
    exact zero_pow hc

/-- **The combinatorial core of Ryser.** The alternating sum over all supersets of `T` vanishes
unless `T` is everything. This is where inclusion–exclusion does its work; every other step of Ryser
is bookkeeping. -/
theorem alternating_sum_superset (T : Finset α) :
    ∑ S ∈ (Finset.univ : Finset α).powerset.filter (fun S => T ⊆ S), (-1 : R) ^ S.card
      = if T = Finset.univ then (-1 : R) ^ Fintype.card α else 0 := by
  classical
  rw [superset_filter_eq_image T]
  rw [Finset.sum_image]
  · have hcard : ∀ U ∈ Tᶜ.powerset, (T ∪ U).card = T.card + U.card := by
      intro U hU
      rw [Finset.mem_powerset] at hU
      refine Finset.card_union_of_disjoint ?_
      refine Finset.disjoint_left.mpr fun x hxT hxU => ?_
      have := hU hxU
      simp only [Finset.mem_compl] at this
      exact this hxT
    have hrw : ∑ U ∈ Tᶜ.powerset, (-1 : R) ^ (T ∪ U).card
        = ∑ U ∈ Tᶜ.powerset, (-1 : R) ^ T.card * (-1 : R) ^ U.card := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [hcard U hU, pow_add]
    rw [hrw, ← Finset.mul_sum, sum_powerset_neg_one_pow_card_ring]
    by_cases hT : T = Finset.univ
    · subst hT
      simp only [Finset.compl_univ, if_pos rfl, mul_one, if_pos rfl]
      congr 1
      simp [Finset.card_univ]
    · rw [if_neg hT]
      have hne : Tᶜ ≠ ∅ := by
        intro h
        exact hT (by simpa using congrArg (fun s : Finset α => sᶜ) h)
      rw [if_neg hne, mul_zero]
  · intro U hU V hV huv
    have huv' : T ∪ U = T ∪ V := huv
    rw [Finset.mem_coe, Finset.mem_powerset] at hU hV
    have hdU : Disjoint T U := Finset.disjoint_left.mpr fun x hxT hxU => by
      have := hU hxU; simp only [Finset.mem_compl] at this; exact this hxT
    have hdV : Disjoint T V := Finset.disjoint_left.mpr fun x hxT hxV => by
      have := hV hxV; simp only [Finset.mem_compl] at this; exact this hxT
    ext x
    constructor
    · intro hx
      have hxu : x ∈ T ∪ U := Finset.mem_union_right _ hx
      rw [huv'] at hxu
      rcases Finset.mem_union.mp hxu with h | h
      · exact absurd hx (Finset.disjoint_left.mp hdU h)
      · exact h
    · intro hx
      have hxv : x ∈ T ∪ V := Finset.mem_union_right _ hx
      rw [← huv'] at hxv
      rcases Finset.mem_union.mp hxv with h | h
      · exact absurd hx (Finset.disjoint_left.mp hdV h)
      · exact h

/-! ## The assembly: from the alternating sum to a sum over surjections

Expand `∏_i ∑_{j∈S} A i j` over `Fintype.piFinset`, swap the two summations, and apply the core
lemma with `T = image f`. Every non-surjective `f` is annihilated. -/

/-- `piFinset (fun _ => S)` is the slice of all functions landing in `S`. -/
theorem piFinset_const_eq_filter (S : Finset α) :
    Fintype.piFinset (fun _ : α => S)
      = (Fintype.piFinset (fun _ : α => (Finset.univ : Finset α))).filter
          (fun f => ∀ i, f i ∈ S) := by
  ext f
  simp [Fintype.mem_piFinset, Finset.mem_filter]

/-- Landing in `S` is the same as having image inside `S`. -/
theorem forall_mem_iff_image_subset (f : α → α) (S : Finset α) :
    (∀ i, f i ∈ S) ↔ Finset.image f Finset.univ ⊆ S := by
  constructor
  · intro h x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact h i
  · intro h i
    exact h (Finset.mem_image_of_mem f (Finset.mem_univ i))

/-- **Ryser, surjection form.** The alternating subset sum collapses onto the surjective `f`. -/
theorem ryser_surjective_form (A : α → α → R) :
    ∑ S ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ S.card * ∏ i, ∑ j ∈ S, A i j
      = ∑ f ∈ (Fintype.piFinset (fun _ : α => (Finset.univ : Finset α))).filter
            (fun f => Finset.image f Finset.univ = Finset.univ),
          (-1 : R) ^ Fintype.card α * ∏ i, A i (f i) := by
  classical
  -- expand each product of sums over the pi-finset, as a filtered sum over ALL functions
  have hexp : ∀ S : Finset α, (∏ i, ∑ j ∈ S, A i j)
      = ∑ f ∈ (Fintype.piFinset (fun _ : α => (Finset.univ : Finset α))),
          if ∀ i, f i ∈ S then ∏ i, A i (f i) else 0 := by
    intro S
    rw [← Finset.sum_prod_piFinset S A, piFinset_const_eq_filter S, Finset.sum_filter]
  simp only [hexp, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  -- inner sum over S, with the indicator, is the alternating superset sum
  have hind : ∀ S ∈ (Finset.univ : Finset α).powerset,
      (if ∀ i, f i ∈ S then (-1 : R) ^ S.card * ∏ i, A i (f i) else 0)
        = (if Finset.image f Finset.univ ⊆ S then (-1 : R) ^ S.card * ∏ i, A i (f i) else 0) := by
    intro S _
    by_cases h : ∀ i, f i ∈ S
    · rw [if_pos h, if_pos ((forall_mem_iff_image_subset f S).mp h)]
    · rw [if_neg h, if_neg (fun hc => h ((forall_mem_iff_image_subset f S).mpr hc))]
  rw [Finset.sum_congr rfl hind, ← Finset.sum_filter, ← Finset.sum_mul,
    alternating_sum_superset (R := R) (Finset.image f Finset.univ)]
  by_cases hs : Finset.image f Finset.univ = Finset.univ
  · rw [if_pos hs, if_pos hs]
  · rw [if_neg hs, if_neg hs, zero_mul]

/-! ## From surjections to permutations, and Ryser's formula

On a finite type a surjective self-map is bijective, so the surjective `f` are exactly the
coercions of permutations. That converts the surjection form into the classical statement. -/

theorem surjective_of_image_univ {f : α → α}
    (h : Finset.image f Finset.univ = Finset.univ) : Function.Surjective f := by
  intro b
  have hb : b ∈ Finset.image f Finset.univ := by rw [h]; exact Finset.mem_univ b
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hb
  exact ⟨a, ha⟩

theorem image_univ_of_surjective {f : α → α} (h : Function.Surjective f) :
    Finset.image f Finset.univ = Finset.univ := by
  refine Finset.eq_univ_of_forall fun b => ?_
  obtain ⟨a, ha⟩ := h b
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩

/-- The surjective self-maps are exactly the underlying functions of permutations.

This is the finite pigeonhole step: on a `Fintype`, surjective self-maps are bijective, so the
filter on the left is literally the image of `Equiv.Perm α`. -/
theorem filter_surj_eq_image_perm :
    (Fintype.piFinset (fun _ : α => (Finset.univ : Finset α))).filter
        (fun f => Finset.image f Finset.univ = Finset.univ)
      = (Finset.univ : Finset (Equiv.Perm α)).image (fun σ : Equiv.Perm α => (σ : α → α)) := by
  classical
  ext f
  constructor
  · intro hf
    rw [Finset.mem_filter] at hf
    have hsurj : Function.Surjective f := surjective_of_image_univ hf.2
    have hbij : Function.Bijective f :=
      ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    exact Finset.mem_image.mpr ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
  · intro hf
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hf
    refine Finset.mem_filter.mpr ⟨?_, image_univ_of_surjective σ.surjective⟩
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_univ _

/-- Reindexing an injective image sum: `σ ↦ ⇑σ` is injective on permutations. -/
theorem perm_coe_injective : Function.Injective (fun σ : Equiv.Perm α => (σ : α → α)) :=
  fun _ _ h => Equiv.ext fun a => congrFun h a

/-- **Ryser's formula.** Mathlib has `Matrix.permanent` but not this. -/
theorem ryser (A : α → α → R) :
    ∑ S ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ S.card * ∏ i, ∑ j ∈ S, A i j
      = (-1 : R) ^ Fintype.card α * (Matrix.of A).permanent := by
  classical
  rw [ryser_surjective_form A, filter_surj_eq_image_perm,
    Finset.sum_image (fun x _ y _ h => perm_coe_injective h),
    ← Matrix.permanent_transpose (Matrix.of A)]
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.transpose_apply]

/-- Ryser in the sign-cleared form used downstream: the alternating Boolean-cube sum, multiplied
through by `(-1)^n`, *is* the permanent. This is the statement the VNP witness consumes. -/
theorem permanent_eq_ryser_sum (A : α → α → R) :
    (Matrix.of A).permanent
      = (-1 : R) ^ Fintype.card α *
          ∑ S ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ S.card * ∏ i, ∑ j ∈ S, A i j := by
  rw [ryser A, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-! ## The Boolean-cube form

`InVNP` sums over `Fin (m n) → Bool`, not over `Finset`. Ryser's subsets have to be transported
onto the Boolean cube, and the two sign/selection gadgets have to be written as *polynomials* in the
witness bits, because they will become circuit gates:

* the sign `(-1)^|S|` becomes `∏ j (1 - 2 y_j)`;
* the selector `∑_{j ∈ S}` becomes `∑_j y_j · A i j`.

Both are what make the summand a small circuit, so this is not a restatement — it is the step that
puts Ryser into VNP shape. -/

/-- The Boolean cube is the powerset: `e ↦ {j | e j}`. -/
def boolEquivFinset : (α → Bool) ≃ Finset α where
  toFun e := Finset.univ.filter (fun j => e j = true)
  invFun S := fun j => decide (j ∈ S)
  left_inv e := by funext j; simp
  right_inv S := by ext j; simp

/-- Transport a sum over subsets to a sum over bit vectors. -/
theorem sum_bool_eq_sum_powerset (F : Finset α → R) :
    ∑ e : α → Bool, F (Finset.univ.filter (fun j => e j = true))
      = ∑ S ∈ (Finset.univ : Finset α).powerset, F S := by
  classical
  rw [Finset.powerset_univ]
  exact Fintype.sum_equiv boolEquivFinset _ _ (fun _ => rfl)

/-- **The selector gadget.** `∑_j y_j · A i j` evaluates on bits to `∑_{j ∈ S} A i j`. -/
theorem sum_select_gadget (A : α → α → R) (e : α → Bool) (i : α) :
    (∑ j, (if e j then (1 : R) else 0) * A i j)
      = ∑ j ∈ Finset.univ.filter (fun j => e j = true), A i j := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : e j = true <;> simp [h]


end OMA.S_mo_404768.InternalRyser



namespace OMA.S_mo_404768

open scoped BigOperators
open Finset

abbrev CornerIndex (m : ℕ) := Option (Fin m ⊕ Fin m)

def colVal {m : ℕ} : CornerIndex m → Fin (m + m + 1)
  | none => ⟨m, by omega⟩
  | some (.inl j) => ⟨j.val, by omega⟩
  | some (.inr j) => ⟨m + m - j.val, by omega⟩

def colDecode {m : ℕ} (j : Fin (m + m + 1)) : CornerIndex m :=
  if hl : j.val < m then some (.inl ⟨j.val, hl⟩)
  else if hm : j.val = m then none
  else some (.inr ⟨m + m - j.val, by have hj := j.isLt; omega⟩)

def colIndex (m : ℕ) : CornerIndex m ≃ Fin (m + m + 1) where
  toFun := colVal
  invFun := colDecode
  left_inv := by
    intro i
    rcases i with _ | (j | j)
    · simp [colDecode, colVal]
    · simp [colDecode, colVal, j.isLt]
    · let v := colVal (some (.inr j))
      have h₁ : ¬ v.val < m := by
        change ¬ m + m - j.val < m
        omega
      have h₂ : v.val ≠ m := by
        change m + m - j.val ≠ m
        omega
      change colDecode v = some (.inr j)
      unfold colDecode
      rw [dif_neg h₁, dif_neg h₂]
      simp only [Option.some.injEq, Sum.inr.injEq]
      apply Fin.ext
      dsimp [v, colVal]
      omega
  right_inv := by
    intro j
    unfold colDecode
    split_ifs with hl hm
    · rfl
    · apply Fin.ext
      exact hm.symm
    · apply Fin.ext
      dsimp [colVal]
      omega

def rowIndex (m : ℕ) : CornerIndex m ≃ Fin (m + m + 1) :=
  (Equiv.optionCongr (Equiv.sumCongr Fin.revPerm Fin.revPerm)).trans (colIndex m)

def correction {m : ℕ} (i j : Fin m) : ℤ :=
  if j.val < i.val then 2 else if j.val = i.val then 1 else 0

def correctionAt {m : ℕ} : CornerIndex m → CornerIndex m → ℤ
  | some (.inl i), some (.inl j) => correction i j
  | some (.inr i), some (.inr j) => correction i j
  | _, _ => 0

def cornerMatrix (m : ℕ) : Matrix (CornerIndex m) (CornerIndex m) ℤ :=
  fun i j => -1 + correctionAt i j

theorem cornerMatrix_eq {m : ℕ} (i j : CornerIndex m) :
    thresholdMatrix (m + m + 1) (rowIndex m i) (colIndex m j) = cornerMatrix m i j := by
  rcases i with _ | (i | i) <;> rcases j with _ | (j | j)
  all_goals
    simp [thresholdMatrix, rowIndex, colIndex, colVal, cornerMatrix, correctionAt, correction,
      Equiv.optionCongr, Equiv.sumCongr, Fin.revPerm, Fin.rev]
    first | omega | (split_ifs <;> omega)

theorem permanent_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (row col : β ≃ α) (A : Matrix α α ℤ) :
    (Matrix.of (fun i j => A (row i) (col j))).permanent = A.permanent := by
  calc
    (Matrix.of (fun i j => A (row i) (col j))).permanent =
        (Matrix.of (fun i j => A (col i) (col j))).permanent := by
      let B : Matrix β β ℤ := Matrix.of (fun i j => A (col i) (col j))
      have h : B.submatrix (row.trans col.symm) id =
          Matrix.of (fun i j => A (row i) (col j)) := by
        ext i j
        simp [B, Matrix.submatrix_apply]
      rw [← h]
      exact Matrix.permanent_permute_cols (row.trans col.symm) B
    _ = A.permanent := by
      unfold Matrix.permanent
      apply Fintype.sum_equiv (Equiv.permCongr col)
      intro σ
      apply Fintype.prod_equiv col
      intro j
      simp

theorem a_odd_eq_cornerMatrix (m : ℕ) :
    a (m + m + 1) = (cornerMatrix m).permanent := by
  rw [a, comparisonForm,
    ← permanent_reindex (rowIndex m) (colIndex m) (thresholdMatrix (m + m + 1))]
  congr 1
  ext i j
  exact cornerMatrix_eq i j

theorem permanentChosen {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ) :
    A.permanent = (-1 : ℤ) ^ Fintype.card α *
      ∑ e : α → Bool, (-1 : ℤ) ^ chosen e * ∏ i, ∑ j, (bit (e j) : ℤ) * A i j := by
  have hy := InternalRyser.permanent_eq_ryser_sum (R := ℤ) A
  rw [← InternalRyser.sum_bool_eq_sum_powerset] at hy
  refine hy.trans (congrArg _ (Finset.sum_congr rfl (fun e _ => ?_)))
  have h : (Finset.univ.filter (fun j => e j = true)).card = chosen e := by
    rw [Finset.card_filter, chosen]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    cases e j <;> rfl
  rw [h]
  refine congrArg _ (Finset.prod_congr rfl (fun i _ => ?_))
  simpa [bit] using (InternalRyser.sum_select_gadget (R := ℤ) A e i).symm

def leftBits {m : ℕ} (e : CornerIndex m → Bool) : Fin m → Bool := fun i => e (some (.inl i))

def rightBits {m : ℕ} (e : CornerIndex m → Bool) : Fin m → Bool := fun i => e (some (.inr i))

theorem chosen_cornerIndex {m : ℕ} (e : CornerIndex m → Bool) :
    chosen e = bit (e none) + chosen (leftBits e) + chosen (rightBits e) := by
  simp [chosen, leftBits, rightBits, Fintype.sum_option, Fintype.sum_sum_type, add_assoc]

theorem dot_correction {m : ℕ} (e : Fin m → Bool) (i : Fin m) :
    (∑ j : Fin m, (bit (e j) : ℤ) * correction i j) =
      2 * (∑ j : Fin m, if j.val < i.val then (bit (e j) : ℤ) else 0) + (bit (e i) : ℤ) := by
  have h (j : Fin m) :
      (bit (e j) : ℤ) * correction i j =
        2 * (if j.val < i.val then (bit (e j) : ℤ) else 0) +
          if j = i then (bit (e j) : ℤ) else 0 := by
    simp only [correction, ← Fin.ext_iff]
    by_cases hlt : j.val < i.val
    · have hne : j ≠ i := by intro eq; subst j; exact (Nat.lt_irrefl _) hlt
      simp [hlt, hne, mul_comm]
    · by_cases heq : j = i <;> simp [hlt, heq]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem rowSum_cornerIndex {m : ℕ} (e : CornerIndex m → Bool) (i : CornerIndex m) :
    (∑ j, (bit (e j) : ℤ) * cornerMatrix m i j) =
      -(chosen e : ℤ) + ∑ j, (bit (e j) : ℤ) * correctionAt i j := by
  simp [cornerMatrix, mul_add, Finset.sum_add_distrib, chosen, Nat.cast_sum, Finset.sum_neg_distrib]

theorem prod_rowSums {m : ℕ} (e : CornerIndex m → Bool) :
    (∏ i, ∑ j, (bit (e j) : ℤ) * cornerMatrix m i j) =
      -(chosen e : ℤ) * cornerWeight (chosen e) (leftBits e) *
        cornerWeight (chosen e) (rightBits e) := by
  simp_rw [rowSum_cornerIndex]
  rw [Fintype.prod_option, Fintype.prod_sum_type]
  have hC : (∑ j : CornerIndex m, (bit (e j) : ℤ) * correctionAt none j) = 0 := by
    simp [correctionAt]
  rw [hC, add_zero]
  have hL (i : Fin m) :
      (∑ j : CornerIndex m, (bit (e j) : ℤ) * correctionAt (some (.inl i)) j) =
        2 * (∑ j : Fin m, if j.val < i.val then (bit (leftBits e j) : ℤ) else 0) +
          (bit (leftBits e i) : ℤ) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simpa [correctionAt, leftBits] using dot_correction (leftBits e) i
  have hR (i : Fin m) :
      (∑ j : CornerIndex m, (bit (e j) : ℤ) * correctionAt (some (.inr i)) j) =
        2 * (∑ j : Fin m, if j.val < i.val then (bit (rightBits e j) : ℤ) else 0) +
          (bit (rightBits e i) : ℤ) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simpa [correctionAt, rightBits] using dot_correction (rightBits e) i
  simp only [hL, hR, cornerWeight, add_assoc, mul_assoc]

def splitBits (m : ℕ) :
    (CornerIndex m → Bool) ≃ Bool × ((Fin m → Bool) × (Fin m → Bool)) :=
  (Equiv.piOptionEquivProd (β := fun _ => Bool)).trans
    (Equiv.prodCongr (Equiv.refl Bool) (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) Bool))

def scale (k : ℕ) : ℤ := (-1 : ℤ) ^ k * -(k : ℤ)

theorem groupedCorner {m : ℕ} (b : Bool) :
    (∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
      let k := bit b + chosen x + chosen y
      scale k * cornerWeight k x * cornerWeight k y) =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
        let k := bit b + r + s
        scale k * cornerCoeff m k r * cornerCoeff m k s := by
  simp only
  calc
    _ = ∑ x : Fin m → Bool, ∑ s ∈ Finset.range (m + 1),
        let k := bit b + chosen x + s
        (scale k * cornerWeight k x) * cornerCoeff m k s := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      exact groupCorner (fun s => scale (bit b + chosen x + s) *
        cornerWeight (↑(bit b + chosen x + s)) x) (fun s => ↑(bit b + chosen x + s))
    _ = _ := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only
      calc
        _ = ∑ x : Fin m → Bool,
            (scale (bit b + chosen x + s) * cornerCoeff m (↑(bit b + chosen x + s)) s) *
              cornerWeight (↑(bit b + chosen x + s)) x := by
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = ∑ r ∈ Finset.range (m + 1),
            (scale (bit b + r + s) * cornerCoeff m (↑(bit b + r + s)) s) *
              cornerCoeff m (↑(bit b + r + s)) r :=
          groupCorner (fun r => scale (bit b + r + s) *
            cornerCoeff m (↑(bit b + r + s)) s) (fun r => ↑(bit b + r + s))
        _ = _ := Finset.sum_congr rfl (fun _ _ => by ring)

def oddValue (m : ℕ) : ℤ :=
  (-1 : ℤ) ^ (m + m + 1) *
    ∑ b : Bool, ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
      let k := bit b + r + s
      let table := cornerTable k m
      scale k * table[r]?.getD 0 * table[s]?.getD 0

theorem a_odd_formula (m : ℕ) : a (m + m + 1) = oddValue m := by
  rw [a_odd_eq_cornerMatrix, permanentChosen]
  unfold oddValue
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  congr 1
  simp_rw [prod_rowSums]
  let term (x : Bool × ((Fin m → Bool) × (Fin m → Bool))) :=
    let k := bit x.1 + chosen x.2.1 + chosen x.2.2
    scale k * cornerWeight k x.2.1 * cornerWeight k x.2.2
  calc
    _ = ∑ x : Bool × ((Fin m → Bool) × (Fin m → Bool)), term x := by
      apply Fintype.sum_equiv (splitBits m)
      intro e
      have h₀ : (splitBits m e).1 = e none := rfl
      have h₁ : (splitBits m e).2.1 = leftBits e := rfl
      have h₂ : (splitBits m e).2.2 = rightBits e := rfl
      simp only [term, h₀, h₁, h₂, ← chosen_cornerIndex, scale]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Fintype.sum_prod_type]
      simp only [term, cornerTable_spec]
      exact groupedCorner b

end OMA.S_mo_404768





namespace OMA.S_mo_404768

open scoped BigOperators

/-- The certificates list the final row first and the initial row last.
The verifier checks the integer recurrence at every adjacent pair. -/
def verifiesRow (k : ℤ) : ℕ → List (List ℤ) → Bool
  | 0, row :: _ => decide (row = [1])
  | m+1, row :: old :: rest => decide (row = cornerStep k m old) && verifiesRow k m (old :: rest)
  | _, _ => false

theorem verifiesRow_sound (k : ℤ) (m : ℕ) (rows : List (List ℤ))
    (h : verifiesRow k m rows = true) :
    rows.head? = some (cornerTable k m) := by
  induction m generalizing rows with
  | zero =>
      cases rows with
      | nil => simp [verifiesRow] at h
      | cons row rows => simpa [verifiesRow, cornerTable] using h
  | succ m ih =>
      cases rows with
      | nil => simp [verifiesRow] at h
      | cons row rows =>
        cases rows with
        | nil => simp [verifiesRow] at h
        | cons old rest =>
          have hh : row = cornerStep k m old ∧ verifiesRow k m (old :: rest) = true := by
            simpa only [verifiesRow, Bool.and_eq_true, decide_eq_true_eq] using h
          have old_eq : old = cornerTable k m := by simpa using ih (old :: rest) hh.2
          simp [cornerTable, hh.1, old_eq]

private def certificate0 : List (List ℤ) :=
    [
      [0, 524288, 412316073984, 1141518721351680, 311254854507233280, 23199735988961280000, 733375530885393285120, 12336203169457627299840, 125959617661202022297600, 847671077784991299840000, 3967400888465895264384000, 13381259733575962426598400, 33274238185376463725049600, 61798385578136969361600000, 86100773502706688325600000, 89601469347855753288000000, 68625934288032203262180000, 37554446178387517804425000, 13897022086389075696562500, 3116301922402398792562500, 319830986772877770815625],
      [0, 262144, 103078821888, 190167221207040, 38740460494848000, 2285107184450764800, 59019945988036239360, 826353133686654013440, 7097770040993888256000, 40389388171560844416000, 160000125660311961024000, 455511686123155056595200, 949894558522662392640000, 1463500831348861905600000, 1663794680581693459800000, 1378380787032888098460000, 809254059062896006560000, 319090065567998517292500, 75801938653031321981250, 8200794532637891559375],
      [0, 131072, 25769607168, 31673062195200, 4814843632435200, 224177359175884800, 4712832919758458880, 54649021837842432000, 392377169589140736000, 1873276460474747328000, 6220393645564588089600, 14767428162104486668800, 25426821283094133302400, 31839626895058022040000, 28718741229111673740000, 18184576379621652000000, 7672880977957024830000, 1937793920453432291250, 221643095476699771875],
      [0, 65536, 6442352640, 5273475072000, 597241163366400, 21880218870558720, 372679209348526080, 3557442294022256640, 21188470948675430400, 84059580797070278400, 231163080521012640000, 450591066871055510400, 627634447710827356800, 621106373164897620000, 426745326916408500000, 193632063301526850000, 52196469237802890000, 6332659870762850625],
      [0, 32768, 1610563584, 877570375680, 73887271342080, 2121523342848000, 29111871048099840, 227070569314068480, 1111400775560275200, 3620320422919200000, 8118849624277392000, 12731601125510467200, 13950317576003608800, 10474939760184900000, 5140069763979150000, 1485668004871050000, 191898783962510625],
      [0, 16384, 402628608, 145926205440, 9108223488000, 203954933145600, 2239030565291520, 14140226568948480, 56206086064128000, 148045386657168000, 265299363889560000, 325468840174077600, 269355593833326000, 143886535167375000, 44826189802143750, 6190283353629375],
      [0, 8192, 100651008, 24237158400, 1117320422400, 19389904934400, 168811800917760, 853262368358400, 2712946908672000, 5662516067208000, 7885577930630400, 7266895619583600, 4259041440954300, 1438865351673750, 213458046676875],
      [0, 4096, 25159680, 4018560000, 136148812800, 1816456561920, 12402564894720, 49430644623360, 123217952457600, 198211715301600, 205977766995000, 133698296031300, 49332526343100, 7905853580625],
      [0, 2048, 6288384, 664519680, 16437146880, 166852224000, 880599202560, 2713061070720, 5157627274800, 6140669535000, 4465252291500, 1814908995900, 316234143225],
      [0, 1024, 1571328, 109443840, 1958880000, 14922230400, 59704555680, 138350131920, 192648456000, 159202543500, 72020198250, 13749310575],
      [0, 512, 392448, 17913600, 229185600, 1285956000, 3796586640, 6356750400, 6081075000, 3101348250, 654729075],
      [0, 256, 97920, 2904000, 26107200, 105099120, 220041360, 249729480, 145945800, 34459425],
      [0, 128, 24384, 463680, 2857680, 7938000, 11060280, 7567560, 2027025],
      [0, 64, 6048, 72240, 294000, 529200, 436590, 135135],
      [0, 32, 1488, 10800, 27300, 28350, 10395],
      [0, 16, 360, 1500, 2100, 945],
      [0, 8, 84, 180, 105],
      [0, 4, 18, 15],
      [0, 2, 3],
      [0, 1],
      [1]
    ]

private def certificate1 : List (List ℤ) :=
    [
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1, 0, 0, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0, 0],
      [-1, 0, 0, 0, 0, 0],
      [1, 0, 0, 0, 0],
      [-1, 0, 0, 0],
      [1, 0, 0],
      [-1, 0],
      [1]
    ]

private def certificate2 : List (List ℤ) :=
    [
      [1048576, 524288, -262144, -68719214592, -142646890659840, -31025632627261440, -1910042107942993920, -50883219121287168000, -729670082555055882240, -6389698134604232448000, -36952310474835967411200, -148423044974727812889600, -427682324546111598163200, -901444027723688344896000, -1402224460180170026400000, -1608023769261403253760000, -1342774376227345591530000, -794115547793661468375000, -315239808366574704112500, -75358652462077922437500, -8200794532637891559375],
      [-524288, -262144, 0, -17179803648, -23760165273600, -3857413933793280, -187532538253885440, -4068363433374535680, -48341525565799065600, -354035953194827904000, -1718538848362438502400, -5788540342792074067200, -13914680788521729216000, -24225265399487023872000, -30638185584345939600000, -27885455660145103020000, -17803205402771253465000, -7569255634617269092500, -1925128600711906590000, -221643095476699771875],
      [262144, 131072, -65536, -4294901760, -3956448460800, -478714849320960, -18322410460999680, -322234743191961600, -3153748136021683200, -19170608197156416000, -77368806056154412800, -215926651386257011200, -426373686791378726400, -600777941803554715200, -600720655356041220000, -416642784483285360000, -190685488425199267500, -51812671669877868750, -6332659870762850625],
      [-131072, -65536, 0, -1073725440, -658513305600, -59263157022720, -1778904204779520, -25222233078282240, -201847079000286720, -1008931375759507200, -3345387370457932800, -7618214567377814400, -12108690039838392000, -13428252953636320800, -10192858904428200000, -5051271216561570000, -1473287438163791250, -191898783962510625],
      [65536, 32768, -16384, -268419072, -109528535040, -7312057159680, -171309569034240, -1944818984908800, -12611745156890880, -51234699900384000, -137466526230633600, -250317528449788800, -311455542836037600, -261032311183644000, -141040427878350000, -44399273708790000, -6190283353629375],
      [-32768, -16384, 0, -67104768, -18198835200, -898083164160, -16322682055680, -147105790191360, -764240706028800, -2485693081872000, -5289430213267200, -7490917719885600, -7006648669020000, -4161641324841000, -1423053644512500, -213458046676875],
      [16384, 8192, -4096, -16773120, -3019161600, -109618629120, -1533611439360, -10853005363200, -44510831164800, -113626913400000, -186542926970400, -197330105372400, -130123475281800, -48700058056650, -7905853580625],
      [-8192, -4096, 0, -4193280, -499699200, -13265091840, -141422561280, -774779765760, -2459906729280, -4795519528800, -5834394165600, -4323830811300, -1787410374750, -316234143225],
      [4096, 2048, -1024, -1047552, -82410240, -1586027520, -12714831360, -52909718400, -126577170720, -181053873000, -153137684700, -70710740100, -13749310575],
      [-2048, -1024, 0, -261888, -13516800, -186426240, -1103699520, -3397418640, -5886480600, -5797291500, -3032429400, -654729075],
      [1024, 512, -256, -65280, -2198400, -21379680, -91128240, -199584000, -235134900, -141891750, -34459425],
      [-512, -256, 0, -16320, -352800, -2363760, -6985440, -10228680, -7297290, -2027025],
      [256, 128, -64, -4032, -55440, -246960, -476280, -415800, -135135],
      [-128, -64, 0, -1008, -8400, -23520, -26460, -10395],
      [64, 32, -16, -240, -1200, -1890, -945],
      [-32, -16, 0, -60, -150, -105],
      [16, 8, -4, -12, -15],
      [-8, -4, 0, -3],
      [4, 2, -1],
      [-2, -1],
      [1]
    ]

private def certificate3 : List (List ℤ) :=
    [
      [3486784401, 3486784400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1162261467, -1162261466, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [387420489, 387420488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-129140163, -129140162, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [43046721, 43046720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-14348907, -14348906, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [4782969, 4782968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1594323, -1594322, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [531441, 531440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-177147, -177146, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [59049, 59048, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-19683, -19682, 0, 0, 0, 0, 0, 0, 0, 0],
      [6561, 6560, 0, 0, 0, 0, 0, 0, 0],
      [-2187, -2186, 0, 0, 0, 0, 0, 0],
      [729, 728, 0, 0, 0, 0, 0],
      [-243, -242, 0, 0, 0, 0],
      [81, 80, 0, 0, 0],
      [-27, -26, 0, 0],
      [9, 8, 0],
      [-3, -2],
      [1]
    ]

private def certificate4 : List (List ℤ) :=
    [
      [1099511627776, 1649265868800, 412316073984, -68719214592, 51539410944, 42768297492480, 7731459983278080, 404324513141391360, 9262630482456637440, 114922002855179520000, 872263218049250227200, 4364929850803211289600, 15097311156621767673600, 37153978436510679744000, 66063949254689978592000, 85169154972442020480000, 78890753860258600260000, 51190919609839334325000, 22095225985443473362500, 5699393883686565562500, 664929286430099315625],
      [-274877906944, -412316073984, -103078821888, 17179803648, 0, 7128049582080, 960195454525440, 39568275405066240, 735614954416742400, 7525643460554419200, 47461160383808371200, 197671673571026054400, 567077467938613632000, 1147515982263626976000, 1652961735942773256000, 1686350445148949580000, 1191403280044177200000, 554674149618606517500, 153135229602083478750, 18997979612288551875],
      [68719476736, 103078821888, 25769607168, -4294901760, 3221176320, 1185323950080, 118987273359360, 3849738994483200, 57772318789785600, 483900236877657600, 2512666051915219200, 8608686149359296000, 20175621555039350400, 32901269527627300800, 37343022366972722400, 28952880229793520000, 14631268351419720000, 4345578914247821250, 575696351887531875],
      [-17179869184, -25769607168, -6442352640, 1073725440, 0, 197553991680, 14700549427200, 371743404963840, 4473595111265280, 30410250030800640, 128532018840825600, 356868990503625600, 669755536773523200, 856200147971968800, 735434123484060000, 406424120872770000, 130636324566247500, 18570850060888125],
      [4294967296, 6442352640, 1610563584, -268419072, 201314304, 32757903360, 1808905512960, 35546325534720, 340215460865280, 1856246359968000, 6293020215081600, 13882647047068800, 20299262143960800, 19541620134036000, 11915702516718000, 4174290690570000, 640374140030625],
      [-1073741824, -1610563584, -402628608, 67104768, 0, 5459650560, 221335994880, 3355430158080, 25275477427200, 109118939529600, 291014757633600, 496410898183200, 543372753924000, 369581468256000, 142305364451250, 23717560741875],
      [268435456, 402628608, 100651008, -16773120, 12579840, 899458560, 26879973120, 311351040000, 1820884665600, 6103388491200, 12466495641600, 15804470682000, 12154390548300, 5197239397350, 948702429675],
      [-67108864, -100651008, -25159680, 4193280, 0, 149909760, 3228825600, 28229160960, 125863657920, 319082924160, 480015736200, 424677953700, 204275471400, 41247931725],
      [16777216, 25159680, 6288384, -1047552, 785664, 24330240, 382314240, 2478833280, 8216374320, 15162147000, 15786470700, 8683775100, 1964187225],
      [-4194304, -6288384, -1571328, 261888, 0, 4055040, 44241120, 208066320, 493970400, 624323700, 401350950, 103378275],
      [1048576, 1571328, 392448, -65280, 48960, 635040, 4974480, 16329600, 26195400, 20270250, 6081075],
      [-262144, -392448, -97920, 16320, 0, 105840, 529200, 1156680, 1122660, 405405],
      [65536, 97920, 24384, -4032, 3024, 15120, 52920, 68040, 31185],
      [-16384, -24384, -6048, 1008, 0, 2520, 4410, 2835],
      [4096, 6048, 1488, -240, 180, 270, 315],
      [-1024, -1488, -360, 60, 0, 45],
      [256, 360, 84, -12, 9],
      [-64, -84, -18, 3],
      [16, 18, 3],
      [-4, -3],
      [1]
    ]

private def certificate5 : List (List ℤ) :=
    [
      [95367431640625, 190727889712448, 95360458071824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-19073486328125, -38144648133316, -19071161805192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [3814697265625, 7628619690272, 3813922424648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-762939453125, -1525620625924, -762681172800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [152587890625, 305089687808, 152501797184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-30517578125, -61006458436, -30488880312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [6103515625, 12197465312, 6093949688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1220703125, -2438217604, -1217514480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [244140625, 487218368, 243077744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-48828125, -97301956, -48473832, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [9765625, 19413152, 9647528, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1953125, -3866884, -1913760, 0, 0, 0, 0, 0, 0, 0],
      [390625, 768128, 377504, 0, 0, 0, 0, 0, 0],
      [-78125, -151876, -73752, 0, 0, 0, 0, 0],
      [15625, 29792, 14168, 0, 0, 0, 0],
      [-3125, -5764, -2640, 0, 0, 0],
      [625, 1088, 464, 0, 0],
      [-125, -196, -72, 0],
      [25, 32, 8],
      [-5, -4],
      [1]
    ]

private def certificate6 : List (List ℤ) :=
    [
      [3656158440062976, 9137647321088000, 6851173908480000, 1141518721351680, -142646890659840, 42768297492480, -35640247910400, -2743415584358400, -124808239090483200, -2496681210127104000, -27107657927212262400, -179759146424457600000, -782030990200011552000, -2331844883434946880000, -4885755343943554080000, -7264912445424938304000, -7631967616455832650000, -5540901284028985875000, -2646346133676557812500, -748405257453791437500, -94989898061442759375],
      [-609359740010496, -1522712155258880, -1141518721351680, -190167221207040, 23760165273600, -7128049582080, 0, -342926948044800, -12172189655808000, -196898926992768000, -1753426562593305600, -9591109249097376000, -34387896275853120000, -83923742709686880000, -141970761229096800000, -166649372381487996000, -133297434881485875000, -69352519365316687500, -21170769069412462500, -2878481759437659375],
      [101559956668416, 253728092979200, 190167221207040, 31673062195200, -3956448460800, 1185323950080, -987769958400, -42001569792000, -1179417552768000, -15327111159360000, -111012436965830400, -495370168413120000, -1442589078490560000, -2825727510918312000, -3755931068173284000, -3344289908895936000, -1911161044580287500, -633970398630318750, -92854250304440625],
      [-16926659444736, -42273698938880, -31673062195200, -5273475072000, 658513305600, -197553991680, 0, -5250196224000, -113216578675200, -1173477399494400, -6839802198028800, -24548320965168000, -56959312337928000, -87175028824884000, -87511611947760000, -55480118087394000, -20159926630593750, -3201870700153125],
      [2821109907456, 7042037350400, 5273475072000, 877570375680, -109528535040, 32757903360, -27298252800, -632388556800, -10752508166400, -87933317472000, -406904933635200, -1152796685040000, -2075653816236000, -2386880315820000, -1699414787070000, -683065749366000, -118587803709375],
      [-470184984576, -1172778106880, -877570375680, -145926205440, 18198835200, -5459650560, 0, -79048569600, -1004107104000, -6407344944000, -23114960668800, -50379517188000, -67733445780000, -54997242300000, -24748759035000, -4743512148375],
      [78364164096, 195239321600, 145926205440, 24237158400, -3019161600, 899458560, -749548800, -9225216000, -92108016000, -449513064000, -1233663631200, -1992160170000, -1881484605000, -962451740250, -206239658625],
      [-13060694016, -32483962880, -24237158400, -4018560000, 499699200, -149909760, 0, -1153152000, -8172964800, -29967537600, -60291831600, -67986418500, -40317527250, -9820936125],
      [2176782336, 5400012800, 4018560000, 664519680, -82410240, 24330240, -20275200, -126403200, -703533600, -1852389000, -2586483900, -1824322500, -516891375],
      [-362797056, -896506880, -664519680, -109443840, 13516800, -4055040, 0, -15800400, -56133000, -102910500, -89189100, -30405375],
      [60466176, 148544000, 109443840, 17913600, -2198400, 635040, -529200, -1512000, -4252500, -4677750, -2027025],
      [-10077696, -24538880, -17913600, -2904000, 352800, -105840, 0, -189000, -255150, -155925],
      [1679616, 4035200, 2904000, 463680, -55440, 15120, -12600, -12600, -14175],
      [-279936, -658880, -463680, -72240, 8400, -2520, 0, -1575],
      [46656, 106400, 72240, 10800, -1200, 270, -225],
      [-7776, -16880, -10800, -1500, 150, -45],
      [1296, 2600, 1500, 180, -15],
      [-216, -380, -180, -15],
      [36, 50, 15],
      [-6, -5],
      [1]
    ]

private def certificate7 : List (List ℤ) :=
    [
      [79792266297612001, 239090696597914128, 238804604763345456, 79506174463043328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-11398895185373143, -34139465097135054, -34082248124935080, -11341678213173168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1628413597910449, 4873796701934472, 4862353772399064, 1616970668375040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-232630513987207, -695602723602246, -693314292663360, -230342083048320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [33232930569601, 99241028036928, 98783393505216, 32775296037888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-4747561509943, -14151131795454, -14059622107800, -4656051822288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [678223072849, 2016358671672, 1998062473704, 659926874880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-96889010407, -287004921846, -283347595440, -93231684000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [13841287201, 40791439728, 40060612176, 13110459648, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1977326743, -5785495854, -5639542920, -1831373808, 0, 0, 0, 0, 0, 0, 0, 0],
      [282475249, 818128872, 789009144, 253355520, 0, 0, 0, 0, 0, 0, 0],
      [-40353607, -115201446, -109401120, -34553280, 0, 0, 0, 0, 0, 0],
      [5764801, 16122528, 14970336, 4612608, 0, 0, 0, 0, 0],
      [-823543, -2236254, -2008440, -595728, 0, 0, 0, 0],
      [117649, 306072, 261384, 72960, 0, 0, 0],
      [-16807, -41046, -32400, -8160, 0, 0],
      [2401, 5328, 3696, 768, 0],
      [-343, -654, -360, -48],
      [49, 72, 24],
      [-7, -6],
      [1]
    ]

private def certificate8 : List (List ℤ) :=
    [
      [1152921504606846976, 4022428711583744000, 5012045006667776000, 2498029467107328000, 311254854507233280, -31025632627261440, 7731459983278080, -2743415584358400, 2400488636313600, 47336293105920000, 847803462336230400, 8124189112732492800, 47352132845008992000, 179585795116728000000, 461099431315242720000, 817239978332826048000, 1001808363009986532000, 834663654115916625000, 451399731307587562500, 142995545468838562500, 20149372316063615625],
      [-144115188075855872, -502270399175458816, -625173252697620480, -311254854507233280, -38740460494848000, 3857413933793280, -960195454525440, 342926948044800, 0, 4733629310592000, 66311128326643200, 518724603177580800, 2473203987334080000, 7641184851780480000, 15795845956570680000, 22069418783856444000, 20592155457553680000, 12302298756810562500, 4258488031203656250, 649979752131084375],
      [18014398509481984, 62694934934847488, 77924644505845760, 38740460494848000, 4814843632435200, -478714849320960, 118987273359360, -42001569792000, 36751373568000, 440286694848000, 5122331223609600, 32295306947904000, 124298398944720000, 307117337206680000, 498030827482188000, 527762336669568000, 352234238089734000, 134478569406431250, 22413094901071875],
      [-2251799813685248, -7822056039841792, -9703591076659200, -4814843632435200, -597241163366400, 59263157022720, -14700549427200, 5250196224000, 0, 44028669484800, 386501321606400, 1947913554787200, 5942480976432000, 11449731144852000, 14024296786500000, 10602368370594000, 4515823565253000, 830114625965625],
      [281474976710656, 975288533811200, 1206787101900800, 597241163366400, 73887271342080, -7312057159680, 1808905512960, -632388556800, 553339987200, 3904860960000, 28628987587200, 112552622582400, 265886977356000, 384980696100000, 335483178030000, 161691892362000, 33204585038625],
      [-35184372088832, -121499654864896, -149822206894080, -73887271342080, -9108223488000, 898083164160, -221335994880, 79048569600, 0, 390486096000, 2027803377600, 6156512762400, 10846205370000, 11144178045000, 6187189758750, 1443677610375],
      [4398046511104, 15118888214528, 18556941455360, 9108223488000, 1117320422400, -109618629120, 26879973120, -9225216000, 8072064000, 31783752000, 139848508800, 309891582000, 387364477500, 253276773750, 68746552875],
      [-549755813888, -1878432919552, -2291194214400, -1117320422400, -136148812800, 13265091840, -3228825600, 1153152000, 0, 3178375200, 8740531800, 14018904900, 11067556500, 3618239625],
      [68719476736, 232899430400, 281674265600, 136148812800, 16437146880, -1586027520, 382314240, -126403200, 110602800, 218295000, 528273900, 510810300, 212837625],
      [-8589934592, -28794981376, -34424839680, -16437146880, -1958880000, 186426240, -44241120, 15800400, 0, 21829500, 24012450, 14189175],
      [1073741824, 3546464768, 4173128960, 1958880000, 229185600, -21379680, 4974480, -1512000, 1323000, 992250, 1091475],
      [-134217728, -434490112, -500169600, -229185600, -26107200, 2363760, -529200, 189000, 0, 99225],
      [16777216, 52841600, 58990400, 26107200, 2857680, -246960, 52920, -12600, 11025],
      [-2097152, -6360256, -6797280, -2857680, -294000, 23520, -4410, 1575],
      [262144, 754208, 756560, 294000, 27300, -1890, 315],
      [-32768, -87472, -79800, -27300, -2100, 105],
      [4096, 9800, 7700, 2100, 105],
      [-512, -1036, -630, -105],
      [64, 98, 35],
      [-8, -7],
      [1]
    ]

private def certificate9 : List (List ℤ) :=
    [
      [12157665459056928801, 48311492771037267200, 71989057763360072544, 47674299035888921088, 11839068584509186944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1350851717672992089, -5357811289950475784, -7968438004731443568, -5266849005654382272, -1305370573200422400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [150094635296999121, 593864886796354688, 881049736790663088, 580883352830576640, 143603867539269120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-16677181699666569, -65778204742717448, -97276101666871680, -63926315387696640, -15751236763875840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1853020188851841, 7279149033128960, 10720241493619584, 7015116471072768, 1721003821730304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-205891132094649, -804574282338824, -1178559159917328, -766959943801152, -187083934128000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [22876792454961, 88794277528448, 129158698949328, 83441716001280, 20200502125440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-2541865828329, -9779907271688, -14095851063840, -9019437248640, -2161627628160, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [282429536481, 1074352997120, 1529946616224, 966550261248, 228527105664, 0, 0, 0, 0, 0, 0, 0, 0],
      [-31381059609, -117614931464, -164851405488, -102381546432, -23764012800, 0, 0, 0, 0, 0, 0, 0],
      [3486784401, 12817236608, 17589597168, 10674385920, 2415240960, 0, 0, 0, 0, 0, 0],
      [-387420489, -1388267528, -1851998400, -1088797440, -237646080, 0, 0, 0, 0, 0],
      [43046721, 149127680, 191446464, 107670528, 22305024, 0, 0, 0, 0],
      [-4782969, -15837704, -19284048, -10178112, -1948800, 0, 0, 0],
      [531441, 1655168, 1870608, 898560, 151680, 0, 0],
      [-59049, -168968, -171360, -71040, -9600, 0],
      [6561, 16640, 14304, 4608, 384],
      [-729, -1544, -1008, -192],
      [81, 128, 48],
      [-9, -8],
      [1]
    ]

private def certificate10 : List (List ℤ) :=
    [
      [100000000000000000000, 444811853229269188608, 769370278550157656064, 633623831281796382720, 234798653580177899520, 23199735988961280000, -1910042107942993920, 404324513141391360, -124808239090483200, 47336293105920000, -42602663795328000, -325527357239884800, -2870243598769747200, -14735213139366720000, -48777626167189920000, -107437332822019200000, -159342994241657226000, -157393717633287135000, -99364720728085312500, -36309213739736437500, -5849817769179759375],
      [-10000000000000000000, -44351481653658648576, -76484984495757852672, -62799727200751779840, -23199735988961280000, -2285107184450764800, 187532538253885440, -39568275405066240, 12172189655808000, -4733629310592000, 0, -27127279769990400, -179827782982848000, -752362274664000000, -1999303749883440000, -3472528078711692000, -3928177481305077000, -2793568148469598500, -1135596808320975000, -201717854109646875],
      [1000000000000000000, 4418935206707331072, 7592073008134422528, 6209840540019916800, 2285107184450764800, 224177359175884800, -18322410460999680, 3849738994483200, -1179417552768000, 440286694848000, -396258025363200, -1897370124249600, -11082997954828800, -36632331583848000, -76475228497668000, -100974936862800000, -82168354872103500, -37653999433800750, -7471031633690625],
      [-100000000000000000, -439866900838416384, -752167450377584640, -612250822032998400, -224177359175884800, -21880218870558720, 1778904204779520, -371743404963840, 113216578675200, -44028669484800, 0, -158114177020800, -644822403825600, -1684999720404000, -2657235180600000, -2524373421570000, -1325296046324250, -298841265347625],
      [10000000000000000, 43733362604802048, 74338985357328384, 60138973811589120, 21880218870558720, 2121523342848000, -171309569034240, 35546325534720, -10752508166400, 3904860960000, -3514374864000, -9954671126400, -36815119941600, -70798307580000, -80759108430000, -49497518070000, -12993098493375],
      [-1000000000000000, -4341670325600256, -7324548846354432, -5879057394954240, -2121523342848000, -203954933145600, 16322682055680, -3355430158080, 1004107104000, -390486096000, 0, -829555927200, -1859349492000, -2681754075000, -1953849397500, -618718975875],
      [100000000000000, 430208790700032, 718847885242368, 571204492185600, 203954933145600, 19389904934400, -1533611439360, 311351040000, -92108016000, 31783752000, -28605376800, -42908065200, -92967474600, -80452622250, -32564156625],
      [-10000000000000, -42526098837504, -70194198896640, -55058374425600, -19389904934400, -1816456561920, 141422561280, -28229160960, 8172964800, -3178375200, 0, -3575672100, -3320266950, -1915538625],
      [1000000000000, 4190762354688, 6809810402304, 5252330603520, 1816456561920, 166852224000, -12714831360, 2478833280, -703533600, 218295000, -196465500, -117879300, -127702575],
      [-100000000000, -411345294336, -655065556992, -494250704640, -166852224000, -14922230400, 1103699520, -208066320, 56133000, -21829500, 0, -9823275],
      [10000000000, 40168161792, 62314737408, 45669254400, 14922230400, 1285956000, -91128240, 16329600, -4252500, 992250, -893025],
      [-1000000000, -3896020224, -5840432640, -4116772800, -1285956000, -105099120, 6985440, -1156680, 255150, -99225],
      [100000000, 374502528, 536485824, 358585920, 105099120, 7938000, -476280, 68040, -14175],
      [-10000000, -35562816, -47924352, -29741040, -7938000, -529200, 26460, -2835],
      [1000000, 3320352, 4113648, 2293200, 529200, 28350, -945],
      [-100000, -302544, -332640, -157500, -28350, -945],
      [10000, 26568, 24444, 8820, 945],
      [-1000, -2196, -1512, -315],
      [100, 162, 63],
      [-10, -9],
      [1]
    ]

private def certificate11 : List (List ℤ) :=
    [
      [672749994932560009201, 3302961647367515402000, 6485144562807437636000, 6365162799868504181760, 3122988526139390939520, 612758636643369000960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-61159090448414546291, -299041193653707771010, -584687859082539352560, -571407129074653613280, -279120003280258828800, -54518630082851343360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [5559917313492231481, 27049113390976161800, 52613564564961436880, 51145148336976998400, 24846469977450278400, 4825690127950786560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-505447028499293771, -2443849233998136010, -4723252956139478400, -4561126120028025600, -2200655165779392000, -424379796392002560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [45949729863572161, 220483548373601600, 422769224164380800, 404902155008348160, 193682181915333120, 37015432561336320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-4177248169415651, -19856785186605010, -37702134667362960, -35737869400834080, -16910234770665600, -3194963020005120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [379749833583241, 1784365205641400, 3346744717461680, 3131480219212800, 1461437964604800, 272087090795520, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-34522712143931, -159904231578010, -295358694976800, -271865609870400, -124658508374400, -22770074046720, 0, 0, 0, 0, 0, 0, 0, 0],
      [3138428376721, 14279994201200, 25874105909600, 23324194882560, 10453909614720, 1862254817280, 0, 0, 0, 0, 0, 0, 0],
      [-285311670611, -1269653055010, -2245268781360, -1970516438880, -857281286400, -147692244480, 0, 0, 0, 0, 0, 0],
      [25937424601, 112253201000, 192463310480, 163147315200, 68230675200, 11230894080, 0, 0, 0, 0, 0],
      [-2357947691, -9852636010, -16234603200, -13147939200, -5212972800, -804948480, 0, 0, 0, 0],
      [214358881, 856560800, 1340302400, 1021224960, 376024320, 52899840, 0, 0, 0],
      [-19487171, -73521010, -107447760, -75307680, -24931200, -3037440, 0, 0],
      [1771561, 6200600, 8263280, 5145600, 1449600, 138240, 0],
      [-161051, -510010, -597600, -312000, -67200, -3840],
      [14641, 40400, 39200, 15360, 1920],
      [-1331, -3010, -2160, -480],
      [121, 200, 80],
      [-11, -10],
      [1]
    ]

private def certificate12 : List (List ℤ) :=
    [
      [3833759992447475122176, 20535679958461113171968, 44982047310157014368256, 51068543017841227726848, 31046606618138297303040, 9055703466503293501440, 733375530885393285120, -50883219121287168000, 9262630482456637440, -2496681210127104000, 847803462336230400, -325527357239884800, 298400077469894400, 1065133791513792000, 5218226345011680000, 14928134665796352000, 28068003199752516000, 34216025572453725000, 26232286272214522500, 11505388715883562500, 2218896395206115625],
      [-319479999370622926848, -1702139996538426097664, -3707848417663897436160, -4185600682365657612288, -2529650801577502310400, -733375530885393285120, -59019945988036239360, 4068363433374535680, -735614954416742400, 196898926992768000, -66311128326643200, 27127279769990400, 0, 76080985108128000, 254813223024360000, 588683881910124000, 844150472173008000, 749493893491843500, 374746946745921750, 82181347970596875],
      [26623333280885243904, 140928333044868841472, 304936677532509732864, 341840656606348247040, 205111879636440268800, 59019945988036239360, 4712832919758458880, -322234743191961600, 57772318789785600, -15327111159360000, 5122331223609600, -1897370124249600, 1739255947228800, 3819332699582400, 12345202033164000, 21045302630352000, 22214486109816000, 12863167508441250, 3287253918823875],
      [-2218611106740436992, -11652361087072403456, -25008178468607262720, -27797234554349568000, -16531426716173107200, -4712832919758458880, -372679209348526080, 25222233078282240, -4473595111265280, 1173477399494400, -386501321606400, 158114177020800, 0, 272809478541600, 515816240940000, 682023696354000, 462801793954500, 142924083427125],
      [184884258895036416, 961863423922700288, 2043925956662870016, 2248292142951579648, 1322491500353802240, 372679209348526080, 29111871048099840, -1944818984908800, 340215460865280, -87933317472000, 28628987587200, -9954671126400, 9125115199200, 11013070068000, 21913761870000, 17193874698000, 6805908734625],
      [-15407021574586368, -79238618660225024, -166347298590105600, -180643508803473408, -104818489084108800, -29111871048099840, -2239030565291520, 147105790191360, -25275477427200, 6407344944000, -2027803377600, 829555927200, 0, 786647862000, 632127746250, 358205722875],
      [1283918464548864, 6511551555018752, 13467916824367104, 14394681838817280, 8211269972505600, 2239030565291520, 168811800917760, -10853005363200, 1820884665600, -449513064000, 139848508800, -42908065200, 39332393100, 19666196550, 21070924875],
      [-106993205379072, -533462629584896, -1083344144762880, -1135212137579520, -633802321152000, -168811800917760, -12402564894720, 774779765760, -125863657920, 29967537600, -8740531800, 3575672100, 0, 1404728325],
      [8916100448256, 43538552465408, 86437146571776, 88358685262848, 48002223709440, 12402564894720, 880599202560, -52909718400, 8216374320, -1852389000, 528273900, -117879300, 108056025],
      [-743008370688, -3536546038784, -6826029027840, -6762747011328, -3547122163200, -880599202560, -59704555680, 3397418640, -493970400, 102910500, -24012450, 9823275],
      [61917364224, 285545503232, 532014937344, 506440408320, 253730030400, 59704555680, 3796586640, -199584000, 26195400, -4677750, 1091475],
      [-5159780352, -22878791936, -40763226240, -36849637440, -17370460800, -3796586640, -220041360, 10228680, -1122660, 155925],
      [429981696, 1814899328, 3053641536, 2579024448, 1118834640, 220041360, 11060280, -415800, 31185],
      [-35831808, -142074944, -221870880, -170988048, -65973600, -11060280, -436590, 10395],
      [2985984, 10922912, 15445584, 10478160, 3395700, 436590, 10395],
      [-248832, -818576, -1009800, -568260, -138600, -10395],
      [20736, 59048, 59796, 24948, 3465],
      [-1728, -4004, -2970, -693],
      [144, 242, 99],
      [-12, -11],
      [1]
    ]

private def certificate13 : List (List ℤ) :=
    [
      [19004963774880799438801, 109993282679689436577600, 265074321757121045238000, 340462139883879851712000, 245798860713107132511360, 94571958053875583877120, 15149234372335894978560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1461920290375446110677, -8404567199562189386316, -20114294417944350152760, -25649683505760721498560, -18380151935708560704000, -7017116770347113687040, -1115000831641667604480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [112455406951957393129, 641372937830790969888, 1522285004404048939320, 1924486210075475712000, 1366646935051141286400, 516843010047516180480, 81314811546635243520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-8650415919381337933, -48869813345292264972, -114842985661236254400, -143677474969369382400, -100916417046984998400, -37725780619858728960, -5863250306917785600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [665416609183179841, 3716801275917646080, 8630552544673310400, 10661864944568985600, 7389045475914216960, 2723199572067287040, 416851162783211520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-51185893014090757, -282051869068050636, -645559317110311560, -785341486812356160, -535399311008016000, -193867442678407680, -29116277426396160, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [3937376385699289, 21345759312696288, 48011302664816520, 57321580784832000, 38293965259804800, 13563860546396160, 1988556333603840, 0, 0, 0, 0, 0, 0, 0, 0],
      [-302875106592253, -1610114366689932, -3545573221990800, -4136713572700800, -2694736764720000, -928304495838720, -131947341926400, 0, 0, 0, 0, 0, 0, 0],
      [23298085122481, 120957940474560, 259554868582800, 294324946291200, 185757417394560, 61758275420160, 8430791086080, 0, 0, 0, 0, 0, 0],
      [-1792160394037, -9041092340556, -18793771686360, -20567824685760, -12470093856000, -3959299998720, -512191088640, 0, 0, 0, 0, 0],
      [137858491849, 671526403488, 1342056405720, 1404481920000, 808640467200, 241579376640, 29032335360, 0, 0, 0, 0],
      [-10604499373, -49479310092, -94140367200, -93051283200, -50066553600, -13771054080, -1490227200, 0, 0, 0],
      [815730721, 3608231040, 6450895200, 5920588800, 2908604160, 712212480, 65802240, 0, 0],
      [-62748517, -259568076, -428357160, -356247360, -154224000, -31772160, -2257920, 0],
      [4826809, 18331488, 27226920, 19776000, 7113600, 1105920, 46080],
      [-371293, -1261452, -1623600, -969600, -259200, -23040],
      [28561, 83520, 87600, 38400, 5760],
      [-2197, -5196, -3960, -960],
      [169, 288, 120],
      [-13, -12],
      [1]
    ]

private def certificate14 : List (List ℤ) :=
    [
      [83668255425284801560576, 518924220313442621849600, 1360300645996968592277504, 1942989866490112690618368, 1617129750774856609234944, 768204286783848518123520, 182240726273916894904320, 12336203169457627299840, -729670082555055882240, 114922002855179520000, -27107657927212262400, 8124189112732492800, -2870243598769747200, 1065133791513792000, -989052806405664000, -1766705012968896000, -5125992669840042000, -7867358260877115000, -7766494693429972500, -4273430094471037500, -1068357523617759375],
      [-5976303958948914397184, -36769355737258894557184, -95583773288712075214848, -135341988361463001710592, -111622638707435932876800, -52522773311667213434880, -12336203169457627299840, -826353133686654013440, 48341525565799065600, -7525643460554419200, 1753426562593305600, -518724603177580800, 179827782982848000, -76080985108128000, 0, -110419063310556000, -180492699642255000, -221899848383713500, -141208994425999500, -42734300944710375],
      [426878854210636742656, 2601660886043384741888, 6696550354223484305408, 9384129396681455370240, 7655622155110957547520, 3561165634028106424320, 826353133686654013440, 54649021837842432000, -3153748136021683200, 483900236877657600, -111012436965830400, 32295306947904000, -11082997954828800, 3819332699582400, -3546523221040800, -3576325937184000, -6649731039451500, -4777747931706750, -1858013084552625],
      [-30491346729331195904, -183772781546839932928, -467504975720824504320, -647073076899254353920, -521018436136029511680, -239018363336989716480, -54649021837842432000, -3557442294022256640, 201847079000286720, -30410250030800640, 6839802198028800, -1947913554787200, 644822403825600, -272809478541600, 0, -223520371074000, -158326929510750, -88476813550125],
      [2177953337809371136, 12954949012943175680, 32500053657844957184, 44321574247331217408, 35127902734118498304, 15844712416599306240, 3557442294022256640, 227070569314068480, -12611745156890880, 1856246359968000, -406904933635200, 112552622582400, -36815119941600, 11013070068000, -10226422206000, -4382752374000, -4656674397375],
      [-155568095557812224, -911046980890968064, -2247853686804430848, -3011361383261417472, -2341395508548096000, -1034433718464706560, -227070569314068480, -14140226568948480, 764240706028800, -109118939529600, 23114960668800, -6156512762400, 1859349492000, -786647862000, 0, -273922023375],
      [11112006825558016, 63882574346559488, 154514536899227648, 202591318896046080, 153876046045962240, 66263372058723840, 14140226568948480, 853262368358400, -44510831164800, 6103388491200, -1233663631200, 309891582000, -92967474600, 19666196550, -18261468225],
      [-793714773254144, -4463690191187968, -10541394479616000, -13464846072437760, -9937020589816320, -4144567277410560, -853262368358400, -49430644623360, 2459906729280, -319082924160, 60291831600, -14018904900, 3320266950, -1404728325],
      [56693912375296, 310555777525760, 712528092683264, 881511654786048, 627739834385664, 251467026370560, 49430644623360, 2713061070720, -126577170720, 15162147000, -2586483900, 510810300, -127702575],
      [-4049565169664, -21492619193344, -47610928155648, -56626662673152, -38558865945600, -14668174160640, -2713061070720, -138350131920, 5886480600, -624323700, 89189100, -14189175],
      [289254654976, 1477692389888, 3135631186688, 3550747749120, 2283938616960, 812120268960, 138350131920, 6356750400, -235134900, 20270250, -2027025],
      [-20661046784, -100758231808, -202729063680, -215773272000, -128920952160, -41878877040, -6356750400, -249729480, 7297290, -405405],
      [1475789056, 6797747840, 12795383744, 12576852288, 6813831024, 1952430480, 249729480, 7567560, -135135],
      [-105413504, -452281024, -782029248, -692323632, -327927600, -78198120, -7567560, -135135],
      [7529536, 29533088, 45716528, 35109360, 13693680, 2432430, 135135],
      [-537824, -1878448, -2505360, -1570140, -450450, -45045],
      [38416, 114920, 124124, 56628, 9009],
      [-2744, -6604, -5148, -1287],
      [196, 338, 143],
      [-14, -13],
      [1]
    ]

private def certificate15 : List (List ℤ) :=
    [
      [332525673007965087890625, 2194644964631590019162768, 6198958404515857029466704, 9713090590093145943555840, 9117281845296356203059840, 5126250702179463736320000, 1598416282996966397583360, 213195948912945018961920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-22168378200531005859375, -144945205371088918240886, -405419630914799091870552, -628766031216128336094480, -583879085081047073472000, -324595238338636259097600, -100011776547473787064320, -13172395817997444833280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [1477891880035400390625, 9558055311584100982472, 26429360652344534552808, 40496936076964776729600, 37129085209332694233600, 20364145416528018739200, 6185064960453904035840, 802265897089636761600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-98526125335693359375, -629129965914184150094, -1716345551034029522880, -2592608951847164611200, -2341173370650768192000, -1263421038524681917440, -377126935451725455360, -48012026186185850880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [6568408355712890625, 41320942225707975488, 110954022211412165184, 164785414414782551040, 146127150761786826240, 77331626790792192000, 22600142762852229120, 2811740660481392640, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-437893890380859375, -2706955981567380326, -7133686402963963752, -10383172265015879280, -9008824663094256000, -4655735762445331200, -1325733237690301440, -160274185100789760, 0, 0, 0, 0, 0, 0, 0, 0],
      [29192926025390625, 176788847477839352, 455656384839081048, 647400935180563200, 547088168807107200, 274641349920537600, 75722612669383680, 8828959762022400, 0, 0, 0, 0, 0, 0, 0],
      [-1946195068359375, -11503239732369854, -28874318913694800, -39850860671512800, -32611611919286400, -15794335680963840, -4181756648509440, -465446465003520, 0, 0, 0, 0, 0, 0],
      [129746337890625, 745137769377008, 1812060516470064, 2414472834090240, 1899404178080640, 879582122496000, 221142719508480, 23161025986560, 0, 0, 0, 0, 0],
      [-8649755859375, -48003168257366, -112365681580152, -143424002032080, -107430308832000, -47000053900800, -11047501301760, -1066023383040, 0, 0, 0, 0],
      [576650390625, 3071543291432, 6864287462088, 8309014156800, 5851170796800, 2378605824000, 511026001920, 43971379200, 0, 0, 0],
      [-38443359375, -194872020014, -411438474720, -466069934400, -303230188800, -111844938240, -21215416320, -1540546560, 0, 0],
      [2562890625, 12230119328, 24061549344, 25050493440, 14689463040, 4741632000, 749629440, 41287680, 0],
      [-170859375, -756776006, -1361839752, -1270232880, -646800000, -172166400, -20321280, -645120],
      [11390625, 45946712, 73679928, 59270400, 24662400, 4838400, 322560],
      [-759375, -2716574, -3734640, -2436000, -739200, -80640],
      [50625, 154448, 171024, 80640, 13440],
      [-3375, -8246, -6552, -1680],
      [225, 392, 168],
      [-15, -14],
      [1]
    ]

private def certificate16 : List (List ℤ) :=
    [
      [1208925819614629174706176, 8439431731420082798592000, 25482187300939859263488000, 43316591770063987169034240, 45088059741653024270254080, 29135947192994832075325440, 11179722638601369383731200, 2200396930121096766259200, 125959617661202022297600, -6389698134604232448000, 872263218049250227200, -179759146424457600000, 47352132845008992000, -14735213139366720000, 5218226345011680000, -1766705012968896000, 1656285949658340000, 1433324379512025000, 2521589186178562500, 1672211776097362500, 641014514170655625],
      [-75557863725914323419136, -521861698252240567664640, -1558165435305060990320640, -2617677198170831627550720, -2691120619764442452787200, -1716350475773955817635840, -649492564932897573888000, -125959617661202022297600, -7097770040993888256000, 354035953194827904000, -47461160383808371200, 9591109249097376000, -2473203987334080000, 752362274664000000, -254813223024360000, 110419063310556000, 0, 79629132195112500, 50431783723571250, 27870196268289375],
      [4722366482869645213696, 32216157214942563532800, 94946282625900638699520, 157326808928592460185600, 159397417425888788889600, 100094758965455715901440, 37254692526404748595200, 7097770040993888256000, 392377169589140736000, -19170608197156416000, 2512666051915219200, -495370168413120000, 124298398944720000, -36632331583848000, 12345202033164000, -3576325937184000, 3352805566110000, 1257302087291250, 1327152203251875],
      [-295147905179352825856, -1984924188375162224640, -5761855681418627481600, -9394639643298755788800, -9355707579524998348800, -5767467651463454576640, -2104338567271868928000, -392377169589140736000, -21188470948675430400, 1008931375759507200, -128532018840825600, 24548320965168000, -5942480976432000, 1684999720404000, -515816240940000, 223520371074000, 0, 69850115960625],
      [18446744073709551616, 122015930519251353600, 347970715389029990400, 556696177401942589440, 543180247863439380480, 327534319403229818880, 116666742563929958400, 21188470948675430400, 1111400775560275200, -51234699900384000, 6293020215081600, -1152796685040000, 265886977356000, -70798307580000, 21913761870000, -4382752374000, 4108830350625],
      [-1152921504606846976, -7480150567867760640, -20894063167229091840, -32686148256242257920, -31125614194657382400, -18275836673438023680, -6321889799184960000, -1111400775560275200, -56206086064128000, 2485693081872000, -291014757633600, 50379517188000, -10846205370000, 2681754075000, -632127746250, 273922023375],
      [72057594037927936, 457091904092774400, 1245989034501918720, 1898026887672115200, 1755421525701043200, 997980998921786880, 332996201144006400, 56206086064128000, 2712946908672000, -113626913400000, 12466495641600, -1992160170000, 387364477500, -80452622250, 21070924875],
      [-4503599627370496, -27824136405872640, -73689605102131200, -108744123154867200, -97090552163404800, -53057855629658880, -16926730748928000, -2712946908672000, -123217952457600, 4795519528800, -480015736200, 67986418500, -11067556500, 1915538625],
      [281474976710656, 1685857982515200, 4314454277452800, 6128512610288640, 5241742333850880, 2727609882117120, 822170334585600, 123217952457600, 5157627274800, -181053873000, 15786470700, -1824322500, 212837625],
      [-17592186044416, -101569656560640, -249504061847040, -338396792997120, -274521399609600, -134326680808320, -37634232636000, -5157627274800, -192648456000, 5797291500, -401350950, 30405375],
      [1099511627776, 6076927296000, 14208667249920, 18210145324800, 13828761460800, 6254225097120, 1590776787600, 192648456000, 6081075000, -141891750, 6081075],
      [-68719476736, -360438224640, -793580860800, -948075585600, -662010148800, -270025675920, -60162102000, -6081075000, -145945800, 2027025],
      [4294967296, 21143836800, 43225915200, 47259051840, 29584835280, 10488638160, 1929727800, 145945800, 2027025],
      [-268435456, -1222664640, -2277606240, -2220538320, -1199998800, -348107760, -47297250, -2027025],
      [16777216, 69357600, 114663120, 95924400, 42084900, 8918910, 675675],
      [-1048576, -3830640, -5405400, -3646500, -1158300, -135135],
      [65536, 203400, 230100, 111540, 19305],
      [-4096, -10140, -8190, -2145],
      [256, 450, 195],
      [-16, -15],
      [1]
    ]

private def certificate17 : List (List ℤ) :=
    [
      [4064231406647572522401601, 29853645869116859476087808, 95709180683382648089656256, 174887805621389677434067968, 199183575846550804905473280, 144759209724766473999482880, 65544603926143952017981440, 16900268226901738979328000, 1899337579449772353454080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-239072435685151324847153, -1735232459876962551902224, -5493532788085013258694240, -9905946560397228939067008, -11124901138064279501644800, -7965714374321748283760640, -3550063536042692463083520, -900004694243656375664640, -99328190962459602124800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [14063084452067724991009, 100681540576258596803072, 314153170770568684880864, 557828046468218610954240, 616291185931343710233600, 433626412410142657413120, 189661012316367303720960, 47120214992729053593600, 5087760977001494937600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-827240261886336764177, -5829713092405147238416, -17887475959761278734080, -31198030450098478740480, -33812320158928769203200, -23303978734101786255360, -9967427982351317237760, -2416834354441261547520, -254092268118971842560, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [48661191875666868481, 336742268159631822848, 1013314169655879478016, 1730750946747993182208, 1833867854605426375680, 1233290842465482178560, 513536585511684833280, 120896004131507404800, 12300259855957032960, 0, 0, 0, 0, 0, 0, 0, 0],
      [-2862423051509815793, -19396233289031651344, -57058992585341258400, -95094821429445280128, -98102182256774841600, -64067626344469063680, -25826165488974090240, -5863780725203681280, -572698405549670400, 0, 0, 0, 0, 0, 0, 0],
      [168377826559400929, 1113479204272082432, 3190021825040931104, 5164959957177646080, 5161398076110931200, 3253777390797373440, 1260700228837969920, 273659936617267200, 25378532315136000, 0, 0, 0, 0, 0, 0],
      [-9904578032905937, -63667063716372496, -176821764077824320, -276645344385795840, -266104959139219200, -160705388240517120, -59293579878973440, -12161872367124480, -1054787580887040, 0, 0, 0, 0, 0],
      [582622237229761, 3623007194713088, 9699974103987776, 14567786830722048, 13380787870222080, 7665583611248640, 2660015642296320, 507269932646400, 40247715594240, 0, 0, 0, 0],
      [-34271896307633, -204977123586064, -525407259521760, -751172701496448, -652117872806400, -349805804113920, -112236163522560, -19441759518720, -1364196556800, 0, 0, 0],
      [2015993900449, 11514748078592, 28015445109344, 37726123653120, 30539626252800, 15069827727360, 4363439431680, 662667264000, 38862028800, 0, 0],
      [-118587876497, -641156136976, -1464558399360, -1831947532800, -1357794547200, -601067335680, -151407083520, -19012976640, -836075520, 0],
      [6975757441, 35302934528, 74639793536, 85115455488, 56293332480, 21531525120, 4443586560, 412876800, 10321920],
      [-410338673, -1915834384, -3678316320, -3725059968, -2115859200, -657807360, -99348480, -5160960],
      [24137569, 101975552, 173127584, 149775360, 68678400, 15482880, 1290240],
      [-1419857, -5283856, -7627200, -5295360, -1747200, -215040],
      [83521, 263168, 303296, 150528, 26880],
      [-4913, -12304, -10080, -2688],
      [289, 512, 224],
      [-17, -16],
      [1]
    ]

private def certificate18 : List (List ℤ) :=
    [
      [12748236216396078174437376, 98084138372642316497715200, 331947934038873334972416000, 647020993064895957860352000, 797606107952845969323786240, 641195795596751231131975680, 332754955574695539386941440, 105265678072661029815091200, 17399392900370277776179200, 847671077784991299840000, -36952310474835967411200, 4364929850803211289600, -782030990200011552000, 179585795116728000000, -48777626167189920000, 14928134665796352000, -5125992669840042000, 1433324379512025000, -1353695247316912500, -451231749105637500, -473793336560919375],
      [-708235345355337676357632, -5377758593850098499977216, -17948682509365846962339840, -34474010036928328945827840, -41839199754663435091968000, -33080374725597539413032960, -16865388749252127249285120, -5234683581600098392166400, -847671077784991299840000, -40389388171560844416000, 1718538848362438502400, -197671673571026054400, 34387896275853120000, -7641184851780480000, 1999303749883440000, -588683881910124000, 180492699642255000, -79629132195112500, 0, -22561587455281875],
      [39346408075296537575424, 294304353535628585074688, 966722657595101299015680, 1825551290682667671552000, 2175813555715409070489600, 1687256590519857222328320, 842432102602187782164480, 255630767147289870336000, 40389388171560844416000, 1873276460474747328000, -77368806056154412800, 8608686149359296000, -1442589078490560000, 307117337206680000, -76475228497668000, 21045302630352000, -6649731039451500, 1257302087291250, -1187451971330625],
      [-2185911559738696531968, -16071491063754421501952, -51832163688484641177600, -95977763561030611353600, -112005815654407234560000, -84900531203774013911040, -41354730695961614131200, -12214278416870449920000, -1873276460474747328000, -84059580797070278400, 3345387370457932800, -356868990503625600, 56959312337928000, -11449731144852000, 2657235180600000, -682023696354000, 158326929510750, -69850115960625],
      [121439531096594251776, 875438689694519951360, 2764327381647631564800, 5003458966634283417600, 5696776702143011696640, 4203692610560863580160, 1988147070339261511680, 568385766293535590400, 84059580797070278400, 3620320422919200000, -137466526230633600, 13882647047068800, -2075653816236000, 384980696100000, -80759108430000, 17193874698000, -4656674397375],
      [-6746640616477458432, -47546612450900197376, -146509156777437757440, -258236660710632714240, -285617343432605184000, -204142064958427115520, -93192102605045283840, -25606313317077292800, -3620320422919200000, -148045386657168000, 5289430213267200, -496410898183200, 67733445780000, -11144178045000, 1953849397500, -358205722875],
      [374813367582081024, 2573424075125301248, 7707699689325588480, 13169713729116672000, 14075049241232179200, 9683327723417187840, 4234801423520828160, 1108076549868288000, 148045386657168000, 5662516067208000, -186542926970400, 15804470682000, -1881484605000, 253276773750, -32564156625],
      [-20822964865671168, -138714604525555712, -401927187245875200, -662055024576691200, -679244397088857600, -446266018702183680, -185156548767590400, -45573451507584000, -5662516067208000, -198211715301600, 5834394165600, -424677953700, 40317527250, -3618239625],
      [1156831381426176, 7440529440081920, 20737088974617600, 32706072325555200, 31947760150775040, 19842022168151040, 7710398931755520, 1755364212201600, 198211715301600, 6140669535000, -153137684700, 8683775100, -516891375],
      [-64268410079232, -396747904295936, -1056133600727040, -1581361293008640, -1455278592768000, -843064354154880, -301491408778560, -61976792077200, -6140669535000, -159202543500, 3032429400, -103378275],
      [3570467226624, 21003122590208, 52934768705280, 74434108320000, 63650340124800, 33776411628960, 10842754562640, 1940754816000, 159202543500, 3101348250, -34459425],
      [-198359290368, -1101938415872, -2600406604800, -3385735204800, -2640725287200, -1251235505520, -347351004000, -50999949000, -3101348250, -34459425],
      [11019960576, 57162442880, 124497854400, 147271924800, 102073411440, 41571850320, 9391341960, 1010809800, 34459425],
      [-612220032, -2922168896, -5761808640, -6030701040, -3573570000, -1176215040, -192972780, -11486475],
      [34012224, 146497568, 254596080, 226746000, 107936400, 25598430, 2297295],
      [-1889568, -7148432, -10526400, -7491900, -2552550, -328185],
      [104976, 335240, 392700, 198900, 36465],
      [-5832, -14756, -12240, -3315],
      [324, 578, 255],
      [-18, -17],
      [1]
    ]

private def certificate19 : List (List ℤ) :=
    [
      [37589973457545958193355601, 301731678458085471038586000, 1072585307421316016511948864, 2215571508599589427592245248, 2929859700251257367161714944, 2571329263727465918331863040, 1497080694564494234555351040, 557334378336883876500602880, 120320792828956512773406720, 11469639401545395732480000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-1978419655660313589123979, -15654124979776460378491434, -54807953849659510030405728, -111404627284950483628197312, -144818561166531960329395200, -124793739118016257226434560, -71247254517194882391982080, -25970170246742916429742080, -5480037280661615684812800, -509564840222164362854400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [104127350297911241532841, 810578392612591648876488, 2789246637857202909892128, 5565782642688434068439040, 7093560859479159228011520, 5984236724802740549591040, 3339051531253279713607680, 1187172211844647629619200, 243782811094341722112000, 21999218033480918630400, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-5480386857784802185939, -41878319363086188795858, -141279568536521592610560, -275989898705933213222400, -343789279546178242667520, -282927103260106458101760, -153662100738918292684800, -53039921482227574702080, -10541041721810474434560, -917134589859969761280, 0, 0, 0, 0, 0, 0, 0, 0],
      [288441413567621167681, 2158021995227588692800, 7116747774192011568384, 13565802297480388558848, 16454513816037598178304, 13153551677747830702080, 6919098188133663866880, 2305066470685118300160, 440258613023333744640, 36617363813302272000, 0, 0, 0, 0, 0, 0, 0],
      [-15181127029874798299, -110868335805284842554, -356190293420496939168, -659933706891802416192, -775937212121451744000, -599353284059257029120, -303467416522801090560, -96852394309662351360, -17616345261561446400, -1384673290179379200, 0, 0, 0, 0, 0, 0],
      [799006685782884121, 5675659733011348728, 17691982512821023968, 31711227054792929280, 35945680678539690240, 26655164141540014080, 12889443341497282560, 3903146852135731200, 667919284339507200, 48834721500364800, 0, 0, 0, 0, 0],
      [-42052983462257059, -289335648864160098, -870840808732964160, -1501496594810110080, -1629792867347124480, -1150803940896529920, -526144544903577600, -149255916542853120, -23631872722698240, -1570976054968320, 0, 0, 0, 0],
      [2213314919066161, 14676234136527600, 42401404169901504, 69836687417806848, 71977510757585664, 47892092591185920, 20429686310584320, 5335559735869440, 763211259740160, 44553535488000, 0, 0, 0],
      [-116490258898219, -739965263315274, -2037463997123808, -3177860881390272, -3076652743718400, -1902840572666880, -743851675607040, -174489936445440, -21750504652800, -1052526182400, 0, 0],
      [6131066257801, 37035651216168, 96326238511008, 140714887864320, 126188553576960, 71217226321920, 24873409290240, 5049896140800, 516973363200, 18579456000, 0],
      [-322687697779, -1836898391538, -4462390949760, -6018570351360, -4905973578240, -2461943393280, -739694592000, -122345717760, -9196830720, -185794560],
      [16983563041, 90070250400, 201417796224, 246055477248, 177573441024, 76245442560, 18533007360, 2229534720, 92897280],
      [-893871739, -4351797594, -8785935648, -9465567552, -5816966400, -2008419840, -352235520, -23224320],
      [47045881, 206174808, 365809248, 334172160, 164263680, 40642560, 3870720],
      [-2476099, -9506178, -14247360, -10362240, -3628800, -483840],
      [130321, 421200, 500544, 258048, 48384],
      [-6859, -17514, -14688, -4032],
      [361, 648, 288],
      [-19, -18],
      [1]
    ]

private def certificate20 : List (List ℤ) :=
    [
      [104857600000000000000000000, 875038955944237257342844928, 3253015905492957340342943744, 7081371305942627790111375360, 9970553513627642259012648960, 9452157259879999143198720000, 6073891268548476574773411840, 2585349623137151483932999680, 682918764519074865823641600, 95453768247232739984640000, 3967400888465895264384000, -148423044974727812889600, 15097311156621767673600, -2331844883434946880000, 461099431315242720000, -107437332822019200000, 28068003199752516000, -7867358260877115000, 2521589186178562500, -451231749105637500, 428670161650355625],
      [-5242880000000000000000000, -43079124219124292074602496, -157541924610490273442168832, -337017316913233834891345920, -465777366146300200452096000, -432860623227069693822566400, -272268207438106166296289280, -113245361845068053309829120, -29172988823433649818624000, -3967400888465895264384000, -160000125660311961024000, 5788540342792074067200, -567077467938613632000, 83923742709686880000, -15795845956570680000, 3472528078711692000, -844150472173008000, 221899848383713500, -50431783723571250, 22561587455281875],
      [262144000000000000000000, 2116577123284682893033472, 7597507094665666516287488, 15932479320946345510502400, 21554594581166475734630400, 19576008283423846074163200, 12010516610911443953602560, 4861957594781324272435200, 1215800212381757114112000, 160000125660311961024000, 6220393645564588089600, -215926651386257011200, 20175621555039350400, -2825727510918312000, 498030827482188000, -100974936862800000, 22214486109816000, -4777747931706750, 1327152203251875],
      [-13107200000000000000000, -103752240182482382946304, -364607438222716625387520, -747383410543256866406400, -986550853675344705945600, -872394889299505430876160, -519870325901986884464640, -203810885577902680197120, -49186446123060928281600, -6220393645564588089600, -231163080521012640000, 7618214567377814400, -669755536773523200, 87175028824884000, -14024296786500000, 2524373421570000, -462801793954500, 88476813550125],
      [655360000000000000000, 5072244454582354608128, 17398705155926037315584, 34743059514597593333760, 44574256665464666050560, 38207806597939410432000, 22000008315066523822080, 8301804562072835573760, 1919355828174187603200, 231163080521012640000, 8118849624277392000, -250317528449788800, 20299262143960800, -2386880315820000, 335483178030000, -49497518070000, 6805908734625],
      [-32768000000000000000, -247202914143464144896, -824765975967946678272, -1597969276791313797120, -1983388005598132224000, -1639053853635995596800, -906065454042820431360, -326557730628848759040, -71641793757485952000, -8118849624277392000, -265299363889560000, 7490917719885600, -543372753924000, 54997242300000, -6187189758750, 618718975875],
      [1638400000000000000, 12004073007970230272, 38793545927028297728, 72576149134706380800, 86658172237245772800, 68581395902629209600, 36104111364894693120, 12304825179097651200, 2529416965499424000, 265299363889560000, 7885577930630400, -197330105372400, 12154390548300, -962451740250, 68746552875],
      [-81920000000000000, -580421833776123904, -1807898422052136960, -3246976628851737600, -3703956338514432000, -2783787617897045760, -1381252850477660160, -439342537625671680, -83176069342766400, -7885577930630400, -205977766995000, 4323830811300, -204275471400, 9820936125],
      [4096000000000000, 27922101876451328, 83326418134529024, 142648596916700160, 154127048216444160, 108839008751616000, 50212721464139520, 14642247896115840, 2491207465546800, 205977766995000, 4465252291500, -70710740100, 1964187225],
      [-204800000000000, -1335050104247296, -3789410397645312, -6129102925144320, -6204059182464000, -4059435774451200, -1709724936759840, -445695556466160, -65682420804000, -4465252291500, -72020198250, 654729075],
      [10240000000000, 63360561347072, 169517553421568, 256167115987200, 239490556219200, 142503965604000, 53398655790480, 11984160988800, 1440403965000, 72020198250, 654729075],
      [-512000000000, -2979586741504, -7429036176000, -10337969524800, -8758079366400, -4616509257360, -1481259059280, -269224595640, -23570246700, -654729075],
      [25600000000, 138510374528, 317147488064, 398625514560, 297995639760, 133855722000, 34569695160, 4539454920, 218243025],
      [-1280000000, -6343909696, -13081313952, -14457557520, -9170616000, -3297894600, -611080470, -43648605],
      [64000000, 284883872, 514893008, 481011600, 243122100, 62355150, 6235515],
      [-3200000, -12449104, -18953640, -14050500, -5038800, -692835],
      [160000, 522728, 629204, 329460, 62985],
      [-8000, -20596, -17442, -4845],
      [400, 722, 323],
      [-20, -19],
      [1]
    ]

private def certificate21 : List (List ℤ) :=
    [
      [278218429446951548637196401, 2406284559894055904438408000, 9319622127232824214779906000, 21277041314549811184373253120, 31695893528963196003672579840, 32175352834253320470083665920, 22527245255665323861183283200, 10734024868145193299882803200, 3328591352633342641830297600, 605997197441902239547392000, 49130080342644828222259200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-13248496640331026125580781, -112700769846707125364568020, -428882839411299762248098920, -960994392264600999226911360, -1403228618250675539576601600, -1394237219567746726833131520, -953874784443095176983552000, -443289513228633126287769600, -133770854652308776820736000, -23637926277555710754816000, -1854227787533406712627200, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [630880792396715529789561, 5267534420988042882567200, 19651012931383234727169960, 43105212357497949572812800, 61519665018900326581324800, 59636476303722073441566720, 39723335711763826951987200, 17928975362074644381696000, 5239400495972182106112000, 893441431222327443456000, 67344925088751825715200, 0, 0, 0, 0, 0, 0, 0, 0],
      [-30041942495081691894741, -245615556372968897088020, -895878406862929092916800, -1918077189846072272409600, -2666660335465793443660800, -2512413843466595647057920, -1622133030788652275712000, -707415873680775168000000, -198981050777506219622400, -32505742704100854988800, -2333439680550115737600, 0, 0, 0, 0, 0, 0, 0],
      [1430568690241985328321, 11421272766743641606400, 40605617474208443764800, 84559154017249144811520, 114064013786485032023040, 103967788911706842071040, 64717237963509317222400, 27096852853242947174400, 7279986731609707315200, 1128598592554008576000, 76242495442098585600, 0, 0, 0, 0, 0, 0],
      [-68122318582951682301, -529411915530768840020, -1828011940862035567320, -3687397530897105048960, -4803111411840427795200, -4211859269965609866240, -2510960584872579840000, -1001309739180329779200, -254425659305545728000, -36965318443941888000, -2311858554214809600, 0, 0, 0, 0, 0],
      [3243919932521508681, 24449132467386245600, 81642797438181361560, 158740851459080217600, 198518422416408057600, 166330745542610288640, 94183681049608550400, 35405755826208768000, 8398224869658624000, 1124139655102464000, 63579244009881600, 0, 0, 0, 0],
      [-154472377739119461, -1124193942768624020, -3612194498138007600, -6729715965924806400, -8023261453343136000, -6368328009317514240, -3388933439603712000, -1184898329911296000, -257766978038169600, -31023914316595200, -1531415376691200, 0, 0, 0],
      [7355827511386641, 51425125923204800, 158031895971783600, 280080375358417920, 315548938332714240, 234703704484085760, 115766266084761600, 36966885890457600, 7193132539084800, 750461386752000, 30492603187200, 0, 0],
      [-350277500542221, -2337872416440020, -6820599557403720, -11396718829330560, -11999605747852800, -8246221409986560, -3700450220544000, -1051897732300800, -176349229056000, -15021490176000, -449622835200, 0],
      [16679880978201, 105488147204000, 289518406337160, 450961621862400, 437395618598400, 272497635164160, 108385985433600, 26401406976000, 3588157440000, 222953472000, 3715891200],
      [-794280046581, -4715923488020, -12037163738400, -17224466803200, -15096391027200, -8303722076160, -2816529408000, -552738816000, -54344908800, -1857945600],
      [37822859361, 208392963200, 487417082400, 628386232320, 484537213440, 226297774080, 61505740800, 8670412800, 464486400],
      [-1801088541, -9072168020, -19065768120, -21555596160, -14058374400, -5236116480, -1016064000, -77414400],
      [85766121, 387202400, 711536760, 678067200, 351187200, 92897280, 9676800],
      [-4084101, -16080020, -24829200, -18720000, -6854400, -967680],
      [194481, 641600, 781200, 414720, 80640],
      [-9261, -24020, -20520, -5760],
      [441, 800, 360],
      [-21, -20],
      [1]
    ]

private def certificate22 : List (List ℤ) :=
    [
      [705429498686404044207947776, 6306004936207242464183451648, 25359568928277156103821459456, 60466556294226591602960498688, 94786193373575461306508574720, 102283889007030050954534584320, 77218956384987548207725608960, 40529920773240708985663488000, 14338568957925298858565713920, 3186197263040329006140672000, 377703132796454973937228800, 13381259733575962426598400, -427682324546111598163200, 37153978436510679744000, -4885755343943554080000, 817239978332826048000, -159342994241657226000, 34216025572453725000, -7766494693429972500, 1672211776097362500, -473793336560919375],
      [-32064977213018365645815808, -281632020736692839281065984, -1111586696348888453193400320, -2598098903518467993667043328, -3986764987199888671535923200, -4204662014452624852047298560, -3096767422600867483520532480, -1582376746229112704247336960, -543655289053584988139059200, -116980204443101016361344000, -13381259733575962426598400, -455511686123155056595200, 13914680788521729216000, -1147515982263626976000, 141970761229096800000, -22069418783856444000, 3928177481305077000, -749493893491843500, 141208994425999500, -27870196268289375],
      [1457498964228107529355264, 12551227124395129058230272, 48506298943632277838168064, 110843238842294954401136640, 166008314611818882537062400, 170546160374914948255457280, 122075965847680305271050240, 60461631699998744600985600, 20070644525598962655360000, 4156745453776550771136000, 455511686123155056595200, 14767428162104486668800, -426373686791378726400, 32901269527627300800, -3755931068173284000, 527762336669568000, -82168354872103500, 12863167508441250, -1858013084552625],
      [-66249952919459433152512, -557998905654324048101376, -2105795540900006718013440, -4690294665437177512181760, -6832421045018658561024000, -6810390565806032246845440, -4716166962381395055575040, -2252016129820773637601280, -717755269475591198691840, -141992276599648694419200, -14767428162104486668800, -450591066871055510400, 12108690039838392000, -856200147971968800, 87511611947760000, -10602368370594000, 1325296046324250, -142924083427125],
      [3011361496339065143296, 24738015711560184004608, 90876291243353512329216, 196587357143760487661568, 277400763418732231864320, 267015053446876102717440, 177900137446575792568320, 81364361600198938060800, 24700789712366438711040, 4622082009454125216000, 450591066871055510400, 12731601125510467200, -311455542836037600, 19541620134036000, -1699414787070000, 161691892362000, -12993098493375],
      [-136880068015412051968, -1093176714161826545664, -3894774093015489331200, -8148512347656073064448, -11083791300277938278400, -10243813878605242091520, -6521818478191812956160, -2833499412059077681920, -811048971325482489600, -141709288206678192000, -12731601125510467200, -325468840174077600, 7006648669020000, -369581468256000, 24748759035000, -1443677610375],
      [6221821273427820544, 48125923370992115712, 165576752720368840704, 333356721963112673280, 434531462202232012800, 382908739164685493760, 230982234738027252480, 94332412427104051200, 25120347389292355200, 4026887815054104000, 325468840174077600, 7266895619583600, -130123475281800, 5197239397350, -206239658625],
      [-282810057883082752, -2109345607772368896, -6972177009594101760, -13426857050000808960, -16652043318015705600, -13869348002540110080, -7841940671008604160, -2969368298503326720, -722461549961511360, -103645016311636800, -7266895619583600, -133698296031300, 1787410374750, -41247931725],
      [12855002631049216, 91969527626016768, 290264221372210176, 530772830417077248, 620746490125681920, 483303635908853760, 252560067601121280, 87040961261654400, 18862470188321760, 2333166342507000, 133698296031300, 1814908995900, -13749310575],
      [-584318301411328, -3984942164818944, -11919462235591680, -20508873275751168, -22365242213529600, -16046290594414080, -7605087106256640, -2324397163168080, -431948341024200, -43356159346500, -1814908995900, -13749310575],
      [26559922791424, 171359189309952, 481313202150144, 770409302449920, 772078762627200, 500772223355040, 209659264935120, 54682972344000, 8194589102700, 595803458250, 13749310575],
      [-1207269217792, -7300326786816, -19033721844480, -27927251943360, -25226427391200, -14402388939120, -5123298660480, -1071660549960, -115494208830, -4583103525],
      [54875873536, 307396672128, 732954726336, 966688849728, 766149617520, 370203659280, 105105840840, 15713497800, 916620705],
      [-2494357888, -12750757824, -27260573760, -31453693488, -21024586800, -8073669240, -1629547920, -130945815],
      [113379904, 518488992, 967182384, 938224560, 496515600, 134913870, 14549535],
      [-5153632, -20513136, -32079600, -24554460, -9157050, -1322685],
      [234256, 779688, 959196, 515508, 101745],
      [-10648, -27804, -23940, -6783],
      [484, 882, 399],
      [-22, -21],
      [1]
    ]

private def certificate23 : List (List ℤ) :=
    [
      [1716155831334586342923895201, 15817311420763982737153686800, 65851992024402606211357190000, 163384028273354129846545248000, 268256192931696278936064049920, 305827704340655759302409994240, 246839557477858005107256606720, 140914012796710209009038131200, 55697722204655463717180211200, 14497629081666624676823040000, 2232928899147232471862476800, 153863455943467214674329600, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [-74615470927590710561908487, -675036717159856528799604766, -2755329351642393454492899720, -6693417643752414568569003120, -10744100708777176389264000000, -11954638032136560757901076480, -9398536462929025092040335360, -5214294240824439787626086400, -1997624039722849345167360000, -502376968665905721163776000, -74473674827869862402457600, -4916106287727489869414400, 0, 0, 0, 0, 0, 0, 0, 0],
      [3244150909895248285300369, 28745971292483860310618888, 114758417146985065698974840, 272221537359216669763968000, 425903740735313978202700800, 460921973987858851004866560, 351588434097701716361994240, 188712211094158069334016000, 69703764424226398642176000, 16830876424109465862144000, 2383389710477332984627200, 149326866772823900160000, 0, 0, 0, 0, 0, 0, 0],
      [-141050039560662968926103, -1221089067721394047344982, -4754559778555641302740800, -10978791843836183900860800, -16682871415595669052595200, -17489367243809191097579520, -12883275197453765744640000, -6653273235513379098624000, -2353939791445623693312000, -541447535087144740454400, -72533190042918007603200, -4260486686987884953600, 0, 0, 0, 0, 0, 0],
      [6132610415680998648961, 51722458979829146527040, 195795294682055703800000, 438498619974069484262400, 644459566400703820293120, 651302562630718277959680, 460694949625922400829440, 227369304361572787814400, 76426479507577341542400, 16577731608336138240000, 2074087869857818214400, 112310947272248524800, 0, 0, 0, 0, 0],
      [-266635235464391245607, -2183642085695835196366, -8006444893059947361720, -17316624229352378338320, -24492905248737717792000, -23723222242183863759360, -16001480247246912337920, -7483833543233740492800, -2365115880243916800000, -477407265374527488000, -54819602786569420800, -2671741699109683200, 0, 0, 0, 0],
      [11592836324538749809, 91838080312189652408, 324720172990323911240, 674803595030973408000, 913069848549476217600, 841557258653168977920, 536617558491716782080, 235295328701841408000, 68964750089883648000, 12723752967045120000, 1308196972796313600, 55347753517056000, 0, 0, 0],
      [-504036361936467383, -3845203826170827142, -13042952445626703600, -25884144177040749600, -33261569447788281600, -28915022029548695040, -17239754012466585600, -6988643175241728000, -1865086383992832000, -306646932617625600, -27203080775270400, -941591966515200, 0, 0],
      [21914624432020321, 160146766126970480, 517895638057226000, 974236628941804800, 1178252225647960320, 955345451575173120, 525055326687682560, 193121100929433600, 45731082365337600, 6452087685120000, 464910011596800, 11771943321600, 0],
      [-952809757913927, -6627854831088766, -20280975865023720, -35834062551257520, -40327148321856000, -30058875005322240, -14940802420346880, -4857008525107200, -982144880640000, -111843680256000, -5845096857600, -81749606400],
      [41426511213649, 272212932589928, 780879853327640, 1281072070080000, 1321999680038400, 888529191137280, 388950193336320, 107500732416000, 17448431616000, 1430618112000, 40874803200],
      [-1801152661463, -11075598763702, -29440414634400, -44184976862400, -41002670016000, -24191677762560, -8968187289600, -1979873280000, -229920768000, -10218700800],
      [78310985281, 445369385120, 1080685628000, 1454860915200, 1181659691520, 588341698560, 173462446080, 27249868800, 1703116800],
      [-3404825447, -17641105966, -38308605720, -45018000720, -30758112000, -12132933120, -2533386240, -212889600],
      [148035889, 684967448, 1295224040, 1276704000, 688723200, 191600640, 21288960],
      [-6436343, -25874662, -40933200, -31759200, -12038400, -1774080],
      [279841, 938960, 1166000, 633600, 126720],
      [-12167, -31966, -27720, -7920],
      [529, 968, 440],
      [-23, -22],
      [1]
    ]

private def certificate24 : List (List ℤ) :=
    [
      [4019988717840603673710821376, 38117431020273295739283046400, 163856984473243158462181146624, 421668769940207570065591369728, 722204786777039635530870226944, 865298935406335892291335618560, 741363059426722952319422300160, 455639832631374204766854021120, 198035644743614471014464122880, 58692357065167745741902080000, 11008962413795558078413747200, 1106350690321282265212953600, 33274238185376463725049600, -901444027723688344896000, 66063949254689978592000, -7264912445424938304000, 1001808363009986532000, -157393717633287135000, 26232286272214522500, -4273430094471037500, 641014514170655625],
      [-167499529910025153071284224, -1557497356015578055392886784, -6557476999845800964946526208, -16504261496840963985089298432, -27602021333171452986522009600, -32233472529197435535250391040, -26860659712263024196763934720, -16017257579648093860245073920, -6735040815847703284032307200, -1924511892372303792279321600, -346600737983509779254284800, -33274238185376463725049600, -949894558522662392640000, 24225265399487023872000, -1652961735942773256000, 166649372381487996000, -20592155457553680000, 2793568148469598500, -374746946745921750, 42734300944710375],
      [6979147079584381377970176, 63498953326597149259071488, 261199948999363041525301248, 641192359214059233117143040, 1043859451658277876470661120, 1183970053880233384870748160, 955754084318332516120350720, 550396265214643618292121600, 222684303614488839925401600, 60953627845146985466918400, 10458149689443712979923200, 949894558522662392640000, 25426821283094133302400, -600777941803554715200, 37343022366972722400, -3344289908895936000, 352234238089734000, -37653999433800750, 3287253918823875],
      [-290797794982682557415424, -2582300183727065929023488, -10348582257054732850790400, -24698294240556628275118080, -38999278098050949737103360, -42784348743533509915299840, -33296462554366407268454400, -18413517711661313833912320, -7120330526192126927523840, -1851885693633682829041920, -299680305318824708678400, -25426821283094133302400, -627634447710827356800, 13428252953636320800, -735434123484060000, 55480118087394000, -4515823565253000, 298841265347625],
      [12116574790945106558976, 104709952887969476280320, 407483662320368692445184, 942005814248312395481088, 1436573703489352438370304, 1516838799370944524267520, 1131463180212010704414720, 596742272932919608535040, 218706258724481306338560, 53490313760385614112000, 8057184129224159529600, 627634447710827356800, 13950317576003608800, -261032311183644000, 11915702516718000, -683065749366000, 33204585038625],
      [-504857282956046106624, -4231737971817291628544, -15930858245610278412288, -35517750421206505869312, -52048246645552614912000, -52579649977689664327680, -37327310875170422346240, -18614185330604496272640, -6397323843630104985600, -1451507809162479868800, -199911270852940046400, -13950317576003608800, -269355593833326000, 4161641324841000, -142305364451250, 4743512148375],
      [21035720123168587776, 170359836772018823168, 617665083669894156288, 1321228546193250938880, 1849210085016709309440, 1774392764459930334720, 1188350411432610666240, 554233080484577894400, 176153264908612992000, 36405825800364820800, 4470535462778985600, 269355593833326000, 4259041440954300, -48700058056650, 948702429675],
      [-876488338465357824, -6827300226696163328, -23714588945463736320, -48369519790524441600, -64183015536112112640, -57974823672732046080, -36223141973924505600, -15577851877140833280, -4494074751793186560, -824550422968752480, -86945836983805800, -4259041440954300, -49332526343100, 316234143225],
      [36520347436056576, 272151465257584640, 899970408752722944, 1737226779123483648, 2165635018188305664, 1820735599993390080, 1046131597834202880, 407040430096460160, 103838860115630640, 16279733693223000, 1386792129422700, 49332526343100, 316234143225],
      [-1521681143169024, -10779672680213504, -33679864123411968, -60961631154369792, -70580455535251200, -54430626211758720, -28211121423444960, -9671809443856560, -2099071890115200, -264371743736100, -16233352685550, -316234143225],
      [63403380965376, 423699769000448, 1239108448720128, 2078809479371520, 2202543399120960, 1528033944638880, 695556678594960, 202068597931200, 35056813591800, 3162341432250, 105411381075],
      [-2641807540224, -16497190707968, -44633372192640, -68376411539520, -65009025184320, -39492754776720, -15179238874800, -3509697030840, -433692539280, -21082276215],
      [110075314176, 634793567360, 1565135363904, 2146602201408, 1782299235024, 911304732240, 277689779640, 45510945480, 3011753745],
      [-4586471424, -24059305664, -52994497248, -63317041872, -44119345200, -17822468160, -3833141130, -334639305],
      [191102976, 893815328, 1711218768, 1711326960, 939174180, 266775390, 30421755],
      [-7962624, -32303408, -51642360, -40562340, -15600900, -2340135],
      [331776, 1121480, 1404564, 770868, 156009],
      [-13824, -36524, -31878, -9177],
      [576, 1058, 483],
      [-24, -23],
      [1]
    ]

private def certificate25 : List (List ℤ) :=
    [
      [9094947017729282379150390625, 88545494236736352434717945088, 392096349777466041968026577184, 1043579864493943048381326497280, 1857902610291309469318348874880, 2328829313430024081462804480000, 2105312123653716576435118571520, 1381399721741143342474804592640, 652003806893149275533195673600, 215515840124081281947402240000, 47257597139224434972033024000, 6156367953516552752883302400, 359167206849578848065945600, 0, 0, 0, 0, 0, 0, 0, 0],
      [-363797880709171295166015625, -3470188917378967015249285656, -15035818742625179411073442512, -39098078402181024218939876160, -67890423473650060786907712000, -82838835856774873924818739200, -72736032435297564729819709440, -46233393865233869610633461760, -21074429804534508825206784000, -6702914526829315906535424000, -1408021995649707906564096000, -174759990305907042208972800, -9647226237764763648000000, 0, 0, 0, 0, 0, 0, 0],
      [14551915228366851806640625, 135693171821659242256083072, 573836617264222670544743568, 1453755055626135305686579200, 2454284263081154428502899200, 2904685843165093537918156800, 2466956202383558092228116480, 1511810857875561136717824000, 661813469530988606447616000, 201200967225915293564928000, 40163238458843229034905600, 4702345490178042023116800, 242535257408679601766400, 0, 0, 0, 0, 0, 0],
      [-582076609134674072265625, -5292318834888133240074264, -21781219185556368536338560, -53585824837631996576832000, -87631730353163440595289600, -100171877167631899226234880, -81888455541285500235448320, -48104490125466830353858560, -20085396475146700323225600, -5788256489248812997017600, -1086739904670070210560000, -118461957165920393625600, -5611343076838814515200, 0, 0, 0, 0, 0],
      [23283064365386962890625, 205805447396471570899968, 821595206801618760787584, 1955469510610506387425280, 3084310538951430918919680, 3388193902960600301568000, 2650287761525930462576640, 1481912453377787709358080, 585141326818758136627200, 158160839242678272000000, 27554973842800115712000, 2747353931573310259200, 116635213692193996800, 0, 0, 0, 0],
      [-931322574615478515625, -7976248069813047240216, -30767511869796748642992, -70532593327082706029760, -106748462297878953552000, -112014567079635802982400, -83237217108540709294080, -43915077097754472529920, -16221172871245934592000, -4055922324672970752000, -643887978952458240000, -57267338587825766400, -2100536516542464000, 0, 0, 0],
      [37252902984619140625, 307920799920964689792, 1142535917692167879408, 2509572367012597286400, 3622127040685423670400, 3604035628577934950400, 2521593716034586152960, 1241450227758130790400, 422963399296069632000, 96030732900630528000, 13540716309735014400, 1034824449628569600, 30887617285324800, 0, 0],
      [-1490116119384765625, -11832957089379578904, -42010041034562721120, -87861660332702256000, -120036303217457827200, -112230318473240647680, -73105327493016698880, -33107845258357309440, -10209438523610726400, -2050746387392102400, -247247597076480000, -15278020440883200, -331576403558400, 0],
      [59604644775390625, 452280244120443648, 1526660745900617184, 3017286600773153280, 3866184964914180480, 3358090602307584000, 2007081466208501760, 820260696714117120, 222981284052172800, 38128016424960000, 3695899705344000, 164807206502400, 1961990553600],
      [-2384185791015625, -17176512397220376, -54703689198179472, -101221727200503360, -120246698547360000, -95609561703321600, -51426738643230720, -18467257545031680, -4256523177984000, -582261571584000, -40466055168000, -980995276800],
      [95367431640625, 647291045123712, 1926823152640848, 3299224428825600, 3580038754617600, 2555262775296000, 1204081522237440, 365298116198400, 67060224000000, 6539968512000, 245248819200],
      [-3814697265625, -24162535249944, -66440351292480, -103706179104000, -100783972396800, -62847947796480, -24939250237440, -6002464849920, -781730611200, -40874803200],
      [152587890625, 891322864128, 2230059441984, 3110788961280, 2634692417280, 1379524608000, 432761978880, 73574645760, 5109350400],
      [-6103515625, -32384282136, -72266915952, -87655296960, -62170416000, -25653196800, -5662863360, -510935040],
      [244140625, 1153256832, 2233107888, 2262796800, 1261180800, 364953600, 42577920],
      [-9765625, -39951384, -64484640, -51216000, -19958400, -3041280],
      [390625, 1329408, 1677984, 929280, 190080],
      [-15625, -41496, -36432, -10560],
      [625, 1152, 528],
      [-25, -24],
      [1]
    ]

private def certificate26 : List (List ℤ) :=
    [
      [19928148895209409152340197376, 198852002217110068482867200000, 905165068871674795405967360000, 2485340305745681956995130982400, 4584968320082845991408463052800, 5988934177198239096567211622400, 5683461606067932428435398656000, 3953637456658217697262473216000, 2006188512966002471919740928000, 728044749894647803995336960000, 181450216131667049220990336000, 28728500923338467915664000000, 2438613979665972796527840000, 61798385578136969361600000, -1402224460180170026400000, 85169154972442020480000, -7631967616455832650000, 834663654115916625000, -99364720728085312500, 11505388715883562500, -1068357523617759375],
      [-766467265200361890474622976, -7487096691129209217541734400, -33316447498895590154659430400, -89284745413443728187364147200, -160475453179300841991585792000, -203803217071882798919390822400, -187600953570692174617466880000, -126235421686601618936283648000, -61759887441338466362062080000, -21525720365325200842097280000, -5128362262398440554384896000, -771672402836566285934880000, -61798385578136969361600000, -1463500831348861905600000, 30638185584345939600000, -1686350445148949580000, 133297434881485875000, -12302298756810562500, 1135596808320975000, -82181347970596875],
      [29479510200013918864408576, 281254539005369218580480000, 1220345140989640823968563200, 3182874872633063544201216000, 5555601699959590813986816000, 6834874260785609692600934400, 6076988547064859230603776000, 3936214214563204078202880000, 1846153108114322150183040000, 613792799037037686306240000, 138635444856529458373536000, 19623794638479748516800000, 1463500831348861905600000, 31839626895058022040000, -600720655356041220000, 28952880229793520000, -1911161044580287500, 134478569406431250, -7471031633690625],
      [-1133827315385150725554176, -10537869005030852101734400, -44453370630633237528576000, -112467704469488277805056000, -189928628613295196427264000, -225380473397474459583590400, -192591531864481595489280000, -119377025027078611403520000, -53300583281645742474432000, -16760943687778250504544000, -3551473173680284140288000, -466607192519581953840000, -31839626895058022040000, -621106373164897620000, 10192858904428200000, -406424120872770000, 20159926630593750, -830114625965625],
      [43608742899428874059776, 393652101356047093760000, 1609062377247461562368000, 3933869727364579249766400, 6399172432964899482316800, 7287158877316948024012800, 5948867764623383937792000, 3503478673914551684352000, 1476231786858567394656000, 434357200756392994080000, 85162128064255530288000, 10199138049576075600000, 621106373164897620000, 10474939760184900000, -141040427878350000, 4174290690570000, -118587803709375],
      [-1677259342285725925376, -14655025741620997734400, -57818035690462664294400, -135984548893243164979200, -211970333555182185984000, -230228950429928178892800, -178245250583890089600000, -98857534693665043296000, -38879890522825191840000, -10554773256370783440000, -1879785878276674368000, -200052164548175940000, -10474939760184900000, -143886535167375000, 1423053644512500, -23717560741875],
      [64509974703297150976, 543428182251607040000, 2059963068121622835200, 4636266223134454272000, 6882293073090419712000, 7076873011711940236800, 5149439672015070432000, 2659568246455760640000, 962463981181182480000, 236574678217517640000, 37293855125675148000, 3395722229950050000, 143886535167375000, 1438865351673750, -7905853580625],
      [-2481152873203736576, -20058306684229734400, -72664637017469952000, -155515442288379264000, -218194426089511872000, -210472985511889900800, -142310349238337280000, -67461142196448000000, -22039141702025448000, -4777800362411076000, -641542098132936000, -47002934821342500, -1438865351673750, -7905853580625],
      [95428956661682176, 736357615320320000, 2533109630231936000, 5116007002675430400, 6721682946593260800, 6012773463737779200, 3722767663019328000, 1588763548099728000, 456274267292844000, 83916494596935000, 9021105992398500, 474351214837500, 7905853580625],
      [-3670344486987776, -26858291797734400, -87062223585638400, -164385015368851200, -199909314143616000, -163394695206019200, -90846231066360000, -33980212019754000, -8249193507555000, -1209219128617500, -92762015346000, -2635284526875],
      [141167095653376, 972046433600000, 2941143436947200, 5131050159648000, 5689964506128000, 4166581162615200, 2024822401938000, 638126732880000, 122979944587500, 12799953416250, 527056905375],
      [-5429503678976, -34846201734400, -97258218048000, -154431379032000, -153098239140000, -97744443577200, -39903982020000, -9947913885000, -1355289185250, -75293843625],
      [208827064576, 1234396880000, 3130322264000, 4434730574400, 3824353234800, 2045652411600, 658513989000, 115602669000, 8365982625],
      [-8031810176, -43066734400, -97263062400, -119610313200, -86208738000, -36256491600, -8190472500, -760543875],
      [308915776, 1472660000, 2881449200, 2954994000, 1670214000, 491428350, 58503375],
      [-11881376, -48984400, -79764000, -63997500, -25236750, -3900225],
      [456976, 1565000, 1989500, 1110900, 229425],
      [-17576, -46900, -41400, -12075],
      [676, 1250, 575],
      [-26, -25],
      [1]
    ]

private def certificate27 : List (List ℤ) :=
    [
      [42391158275216203514294433201, 432850746347329974756872553488, 2021558765545193557715568677856, 5713297957963356863095636651008, 10891610335303077250499780511360, 14774351816788134430671897845760, 14653338909952460397726454087680, 10743473537452701041489805312000, 5812830605260167849595796520960, 2287567059632210962894159872000, 634856231691578718626041036800, 117292721114983500112881254400, 12879388236187651203189964800, 631554965164855859871744000, 0, 0, 0, 0, 0, 0, 0],
      [-1570042899082081611640534563, -15681185238847834114168746194, -71530883470123719085892120400, -197124691505744525866952857248, -365742973957272985955827545600, -481822252091601216674529530880, -462945525099122728728932106240, -327864322004998679944981217280, -170768976472743971841456537600, -64430810544974582719954944000, -17058535333111722409485926400, -2988301823262633131193139200, -308726981045706226139136000, -14101003073443407593472000, 0, 0, 0, 0, 0, 0],
      [58149737003040059690390169, 566771683070751702488744072, 2518624481583725140267924464, 6748331090995360608621834240, 12146123796703461778073203200, 15481883750055229686424227840, 14349025673215936916409630720, 9767535583075043316557414400, 4868959043258495640251596800, 1749024456932180701937664000, 438048525379182399140659200, 72002134197507747269836800, 6906148085225079019929600, 288706902993249553612800, 0, 0, 0, 0, 0],
      [-2153693963075557766310747, -20431025601231488022586586, -88186081180616062075036800, -228963681191514630617667840, -398255272256482587669465600, -489016991143443712257285120, -434983587661389168019537920, -282905027370430381867991040, -134008974073939187075973120, -45437190688087647908659200, -10650142839211602267340800, -1620255432447626733158400, -141708785144857362432000, -5289332703534828748800, 0, 0, 0, 0],
      [79766443076872509863361, 734283923249312110645568, 3067968131418807453023616, 7688970585728612697673728, 12867150554837385985052160, 15141663597433574383902720, 12847798006830131858472960, 7925835021139118142259200, 3536268529115433578987520, 1119389488548145790976000, 242146704403776562790400, 33475041204993471283200, 2602873441627825766400, 83585820279177216000, 0, 0, 0],
      [-2954312706550833698643, -26298871715159617379234, -105947617837172897214000, -255148713967181378998368, -408640856604934652899200, -458007539914397095983360, -367978491213318554849280, -213395088011742951874560, -88684315724956196044800, -25838481255398203392000, -5062693480084419379200, -619776064897391001600, -41256394012753920000, -1073032253669376000, 0, 0],
      [109418989131512359209, 938159119909611841592, 3627469519971400565904, 8349732596562407930880, 12718221298615078646400, 13475268031725040020480, 10158280180381194301440, 5475320422031248588800, 2089133696416473907200, 549682699025940480000, 95033126839556505600, 9915460772010393600, 531516974904115200, 9998303861145600, 0],
      [-4052555153018976267, -33311707437244738346, -122956023542501167200, -268795241839399154880, -386437708517215555200, -383493486965597648640, -268158959262108794880, -132391922489363496960, -45493693322191994880, -10527307311557836800, -1544952621013401600, -129149009185996800, -4973646053376000, -51011754393600],
      [150094635296999121, 1176369876780910448, 4118397673902578976, 8485261572073448448, 11406972477670872960, 10480469551030702080, 6698096429707837440, 2970659421034905600, 895070933615738880, 175177552822272000, 20504599776460800, 1224282105446400, 25505877196800],
      [-5559060566555523, -41273372082018674, -135992901910179600, -261591320478547488, -325007687794732800, -272372421807383040, -156009178719313920, -60502378381885440, -15367490275737600, -2389183340544000, -198733293158400, -6376469299200],
      [205891132094649, 1436808105902312, 4413456842109744, 7833108092958720, 8860290838713600, 6640422747678720, 3317494317096960, 1081342918656000, 217397750169600, 23911759872000, 1062744883200],
      [-7625597484987, -49541702851706, -140193737985600, -226135517013120, -228293710444800, -148890350568960, -62349913866240, -16034163425280, -2271617187840, -132843110400],
      [282429536481, 1687941396128, 4334049759936, 6227924871168, 5459748053760, 2977346211840, 980824965120, 177124147200, 13284311040],
      [-10460353203, -56638888514, -129335497200, -161073520608, -117804086400, -50404273920, -11623772160, -1107025920],
      [387420489, 1862638232, 3679659984, 3815285760, 2184124800, 652354560, 79073280],
      [-14348907, -59582666, -97812000, -79210560, -31574400, -4942080],
      [531441, 1830608, 2342496, 1317888, 274560],
      [-19683, -52754, -46800, -13728],
      [729, 1352, 624],
      [-27, -26],
      [1]
    ]

private def certificate28 : List (List ℤ) :=
    [
      [87732524600823436081182539776, 915359072025789363539371622400, 4378743185195690559861719040000, 12711939399994277233476403200000, 24980817393093301133016991334400, 35084138582653587975929433292800, 36227427760063211665290471014400, 27854139502650999957971521536000, 15959725137793195101721437696000, 6743882592535726632061267200000, 2051886754283302449033865344000, 430184156564913946103196288000, 57302135745601295699710560000, 4079378068685485445880000000, 86100773502706688325600000, -1608023769261403253760000, 78890753860258600260000, -5540901284028985875000, 451399731307587562500, -36309213739736437500, 2218896395206115625],
      [-3133304450029408431470804992, -31952301995192128303448457216, -149163984804828639678146150400, -421871261340146296403592806400, -806076045247511445427077120000, -1098260762386159472934164889600, -1097312174968656289088104243200, -813889777008653972974996992000, -448263169723391121087206400000, -181298772557842430010199680000, -52524725157840072367758528000, -10418513410005573254814432000, -1302392173893357356409600000, -86100773502706688325600000, -1663794680581693459800000, 27885455660145103020000, -1191403280044177200000, 69352519365316687500, -4258488031203656250, 201717854109646875],
      [111903730358193158266814464, 1112726972135419731932479488, 5056075437560131099159756800, 13890069376193785505587200000, 25719229417372097490487296000, 33866411303116090034161459200, 32598948925980172406709964800, 23207538794210813348167680000, 12213763783220878963418880000, 4694737094241276141259200000, 1284011413708573387053216000, 238405585674259924240320000, 27591061380514433802000000, 1663794680581693459800000, 28718741229111673740000, -416642784483285360000, 14631268351419720000, -633970398630318750, 22413094901071875],
      [-3996561798506898509529088, -38646915522143595083661312, -170412606229439217586176000, -453208156041667431868416000, -810092907024854071062528000, -1026369226091325704665190400, -946917005151727214212608000, -643127408352493223927040000, -321092289553205587697280000, -116272190915601467658912000, -29695211933520022265376000, -5089850356603294730448000, -535452399374490037440000, -28718741229111673740000, -426745326916408500000, 5051271216561570000, -130636324566247500, 3201870700153125],
      [142734349946674946768896, 1338195695137821981573120, 5706571410458069501952000, 14634409709142356060160000, 25138515156643229689958400, 30485413228616907808665600, 26791561266577486341580800, 17232427810987923485952000, 8089227334196881864992000, 2729069023943576714400000, 641698839753478979472000, 99659746388156979024000, 9288416858426285580000, 426745326916408500000, 5140069763979150000, -44399273708790000, 640374140030625],
      [-5097655355238390956032, -46175346174860977913856, -189674489836939377254400, -466904383767852290150400, -766676154875916579840000, -884364793665249599539200, -734834985891765196838400, -443564501615103252384000, -193574067766711632000000, -59975427850974876240000, -12739998636838136664000, -1746625988381670396000, -138821729129483400000, -5140069763979150000, -44826189802143750, 213458046676875],
      [182059119829942534144, 1586913459209712672768, 6250068889862356684800, 14688763604591731200000, 22910605958974511232000, 24947960024707438118400, 19419979091983671801600, 10876058231096298240000, 4348775896871646240000, 1213889298538676760000, 226874368748755728000, 26417567856730050000, 1683472461458287500, 44826189802143750, 213458046676875],
      [-6502111422497947648, -54282940415471849472, -203874807478148352000, -454529228754287232000, -668274607756723968000, -680596804296093484800, -490614588684380160000, -251202814345042560000, -90261609198841080000, -22101159735142488000, -3495491391559167000, -324854685969313500, -14799757902930000, -213458046676875],
      [232218265089212416, 1846655663771658240, 6571183995160704000, 13790545312072320000, 18933657810160262400, 17825405883502694400, 11723918041552147200, 5381717408697168000, 1691606907148158000, 349348375651275000, 43919501337211500, 2903029434805500, 71152682225625],
      [-8293509467471872, -62412727236535296, -208786075593638400, -408566616973574400, -517687942685760000, -443851942915180800, -261152188249629600, -104602470353766000, -27647899379100000, -4522148248117500, -402520888019250, -14230536445125],
      [296196766695424, 2092900559067648, 6519315067372800, 11755562292000000, 13541056727688000, 10365103616061600, 5309089173536400, 1783295196480000, 372088485405000, 42917490866250, 2032933777875],
      [-10578455953408, -69510855704832, -199230986448000, -326056800168000, -334693196208000, -222551827117200, -95356757034000, -25210274355000, -3696243232500, -225881530875],
      [377801998336, 2281161605760, 5925081096000, 8626360680000, 7676981096400, 4260510349200, 1433005068600, 265371309000, 20534684625],
      [-13492928512, -73725097536, -170081402400, -214294928400, -158839380000, -69031229400, -16217135550, -1579591125],
      [481890304, 2335156128, 4654270800, 4874850000, 2823376500, 854837550, 105306075],
      [-17210368, -71941392, -118989000, -97186500, -39123000, -6194475],
      [614656, 2128680, 2740500, 1552500, 326025],
      [-21952, -59076, -52650, -15525],
      [784, 1458, 675],
      [-28, -27],
      [1]
    ]

private def certificate29 : List (List ℤ) :=
    [
      [176994576151109753197786640401, 1884447850262509695568890900800, 9218955802275003197899682980784, 27441882303222442855592744759808, 55468633480989968832045319810944, 80440758023131321362691254190080, 86187649462191335039135786311680, 69193492994028033534987990466560, 41743227679232302520507332362240, 18786637511305718358744760320000, 6190724872167763831320556339200, 1443173840453541205865240985600, 223951952145904551334615449600, 20584036075783229678813184000, 838733325962517688614912000, 0, 0, 0, 0, 0, 0],
      [-6103261246589991489578849669, -63465056865110738291136411484, -302754572951284960093205451288, -877207502277895817971991909952, -1722384210994107658888642752000, -2420688094907850957100968376320, -2506780220814706930077550325760, -1939000630732848176916479016960, -1122862988382494464898202009600, -482934695519616798178757836800, -151264212996843983281441996800, -33294305211255619944815001600, -4837224175674166333145088000, -411713124362188115410944000, -15307077238141457793024000, 0, 0, 0, 0, 0],
      [210457284365172120330305161, 2132305663069848848958809888, 9892585028458755600811055768, 27816759199777638415327242240, 52876928980904743511973496320, 71744711331039794045342023680, 71492671579764155133023170560, 53007859030441446319207219200, 29288689381254939725330841600, 11951856631323411043162521600, 3527294075956652538868531200, 725136086228914233409536000, 97281531660136186537574400, 7528999240547789753548800, 249078757045878285926400, 0, 0, 0, 0],
      [-7257147736730073114838109, -71448352831163214879383068, -321397114193940480557883840, -874053411266220299214696960, -1602273996811804615678579200, -2089433231305457985882654720, -1993110200956818316890316800, -1407873054342156883264143360, -736805124651134104587141120, -282745012319072889828802560, -77760439196213737842278400, -14721796094172047238758400, -1790151019020780621004800, -122798388154889089843200, -3481980736100106240000, 0, 0, 0],
      [250246473680347348787521, 2386720428448647744938240, 10373695322171025567579584, 27177596675396334156208128, 47826993807289774487714304, 59625966061034868217282560, 54108400697540628763484160, 36142576212100454869893120, 17754542898594441262202880, 6335499775994508607488000, 1600604604029850196377600, 273851323133320809676800, 29408616044171152588800, 1721307992734826496000, 39364750630453248000, 0, 0],
      [-8629188747598184440949, -79448264574662910392284, -332321617729191595895208, -834864254343292863248832, -1402856200558920547440000, -1661518002624024066762240, -1423592744135776209515520, -891006153728535701176320, -406188980491918572748800, -132839273644680521318400, -30245763064782775910400, -4555031230722657484800, -415685731967041536000, -19521688288886784000, -321374052679680000, 0],
      [297558232675799463481, 2633949409620019459808, 10553557323162843597608, 25286038199451505082880, 40312540960523211219840, 45014062284924202229760, 36078801353361209963520, 20916355471650422784000, 8720000299139434905600, 2563570005000663859200, 512229223864015257600, 65313919972933632000, 4760442425887948800, 159972861778329600, 1428329123020800],
      [-10260628712958602189, -86913029839154762908, -331752741893792790480, -753216191043499048320, -1130561178931725340800, -1179096774015247127040, -873827024769809510400, -462341538355564707840, -172862981704732999680, -44474020413078896640, -7498779970358476800, -760525744295116800, -39457592023449600, -714164561510400],
      [353814783205469041, 2852082070718578880, 10303944322204389584, 21996588143938856448, 30792201893574785664, 29644880849671127040, 20012892322101719040, 9475684080129146880, 3092569583301918720, 669380492132352000, 89441672114995200, 6427481053593600, 178541140377600],
      [-12200509765705829, -92980288788104284, -315458272548547128, -627199547946683712, -809229135178464000, -708436744531676160, -427119465913620480, -176118175034081280, -48224240986521600, -8244509117644800, -777397882060800, -29756856729600],
      [420707233300201, 3007425416877728, 9490608468389048, 17366301943710720, 20341452019848960, 15874089691299840, 8316814792366080, 2869942557081600, 618849629798400, 74392141824000, 3719607091200],
      [-14507145975869, -96341678872348, -279428992708320, -463478526900480, -483091639430400, -326960889615360, -143030516428800, -38763619614720, -5858381168640, -371960709120],
      [500246412961, 3049436270720, 8005745986784, 11797418400768, 10645163553024, 6003032555520, 2057407672320, 389673123840, 30996725760],
      [-17249876309, -95053323484, -221374383048, -281931878592, -211555344000, -93259246080, -22278896640, -2214051840],
      [594823321, 2903639648, 5835190088, 6169013760, 3611287680, 1107025920, 138378240],
      [-20511149, -86271388, -143685360, -118285440, -48048000, -7687680],
      [707281, 2461760, 3187184, 1817088, 384384],
      [-24389, -65884, -58968, -17472],
      [841, 1568, 728],
      [-29, -28],
      [1]
    ]

private def certificate30 : List (List ℤ) :=
    [
      [348678440100000000000000000000, 3783715774738060176822853173248, 18903728207294933307893814657024, 57601608801949717743559252377600, 119523844980626183541380888985600, 178555704019344412151150592000000, 197926529789215814964158973542400, 165296828669631122578377063628800, 104480149029224239993405114368000, 49744994910217358998019155200000, 17581117441442743832421697920000, 4487515504489496521355144832000, 789052832960165467187221728000, 87827008776091913870942400000, 5184966512014166560082400000, 89601469347855753288000000, -1342774376227345591530000, 51190919609839334325000, -2646346133676557812500, 142995545468838562500, -5849817769179759375],
      [-11622614670000000000000000000, -123094998189573577743673327616, -599237048314478719569793646592, -1775861774753656239763100467200, -3576319280058731364855889920000, -5172649956905552674458845184000, -5535898922667239674968939724800, -4449159186518003006494068019200, -2695911516532442492571006720000, -1224845432941300549549672320000, -410781767908843778737530240000, -98809949163737814089671584000, -16230531469000128093253440000, -1668587857772818351168800000, -89601469347855753288000000, -1378380787032888098460000, 17803205402771253465000, -554674149618606517500, 21170769069412462500, -649979752131084375],
      [387420489000000000000000000, 3994993000306199205131190272, 18898932204085051578125058048, 54307852902147081262915584000, 105783575604970386173128704000, 147559743460058728241157120000, 151792433162562435465941913600, 116792988922152600223315968000, 67429763050010963515804800000, 29021542774263168653684160000, 9154479739194892354700448000, 2052453938872972862170944000, 310558982814886343009472000, 28948235924596659030360000, 1378380787032888098460000, 18184576379621652000000, -190685488425199267500, 4345578914247821250, -92854250304440625],
      [-12914016300000000000000000, -129303090271649971611828224, -592605721798096244023296000, -1645529577383111465097216000, -3088017969325401021631488000, -4135568305211265339344793600, -4067590853530466334355046400, -2977746525758417033705011200, -1625968940259622000730688000, -656995545907340220348768000, -192752873421414993086400000, -39709759760029740549168000, -5431777415779693194216000, -447337211424548264820000, -18184576379621652000000, -193632063301526850000, 1473287438163791250, -18570850060888125],
      [430467210000000000000000, 4172126470773213271851008, 18459934887969980218589184, 49334633549327581651353600, 88787336258675756529561600, 113551712188953722611200000, 106117128996685866930124800, 73359708300922330993305600, 37540951124699073987936000, 14080265107187688208800000, 3786995724235042278960000, 703349780239295004816000, 84721492350771360084000, 5932437417672866100000, 193632063301526850000, 1485668004871050000, -6190283353629375],
      [-14348907000000000000000, -134143148849043331137536, -570694994963300395302912, -1461135778135211323699200, -2508236970980268003840000, -3043936789918404726528000, -2682351666013120951449600, -1734983123668704676166400, -822586019262035988960000, -282220571398435029360000, -68256943885225695600000, -11129660659032968052000, -1135644622923430620000, -63553575763928250000, -1485668004871050000, -6190283353629375],
      [478296900000000000000, 4295447812465833254912, 17489150154873957593088, 42662792677640099328000, 69408760881570259968000, 79317640570271463360000, 65295360843220174867200, 39060124333372606464000, 16906011018674778000000, 5203535679638576280000, 1101805140920135652000, 151676798843968398000, 12317838502608639000, 491095812721263750, 6190283353629375],
      [-15943230000000000000, -136896219373779759104, -530498162760842465280, -1225014108692459904000, -1874247108256531008000, -1997922564844215609600, -1518601783954448793600, -827743375384186060800, -320704313422284792000, -86198300429072832000, -15362383620033450000, -1676918282958418500, -96568420316618250, -2063427784543125],
      [531441000000000000, 4338729656206419968, 15898171617048812544, 34481659094426649600, 49144043140214457600, 48294882944985600000, 33388833777762355200, 16258325072639126400, 5487816952335564000, 1238056670725875000, 174376024204882500, 13441758139309500, 412685556908625],
      [-17714700000000000, -136607262721657856, -469606750906309632, -947562096740371200, -1243187041599360000, -1109397753569952000, -683904247774070400, -289497053779995600, -81811510402545000, -14542252957732500, -1441124166982500, -58955079558375],
      [590490000000000, 4267251882916352, 13630421156444928, 25283398659552000, 30075857837712000, 23890236948900000, 12777208096942800, 4517782258248000, 1003198323487500, 125056229366250, 6550564395375],
      [-19683000000000, -132015888675584, -387153544700160, -650190001752000, -687340354428000, -472804475295600, -210773503684800, -58414543475400, -9070012239750, -595505854125],
      [656100000000, 4035321024128, 10699995271104, 15945421665600, 14572529823600, 8339067450000, 2907290118600, 561913216200, 45808142625],
      [-21870000000, -121467536576, -285398914752, -367102033200, -278599230000, -124424181000, -30179482200, -3053876175],
      [729000000, 3583090592, 7255979568, 7737606000, 4574286000, 1418208750, 179639775],
      [-24300000, -102799664, -172322640, -142897500, -58529250, -9454725],
      [810000, 2832488, 3686364, 2114100, 450225],
      [-27000, -73196, -65772, -19575],
      [900, 1682, 783],
      [-30, -29],
      [1]
    ]

private def certificate31 : List (List ℤ) :=
    [
      [671790528819082282036142601601, 7421939290019587932575339418000, 37820216153168292811260694170000, 117792824319020919525964593166080, 250471414319978597869420986648960, 384631211060983008816590211194880, 439950123377143377954255549849600, 380962338351631482285894736281600, 251224538987828919407792254156800, 125824817525146433116326199296000, 47314934248129282331678579097600, 13064890741648177653507686400000, 2550996279982466043837677568000, 330285350596833066268753920000, 25129297146922691953950720000, 836553150498995108315136000, 0, 0, 0, 0, 0],
      [-21670662219970396194714277471, -233511014600706070577031417030, -1158589175716611956855696833080, -3506780230015560345908659020240, -7230812556504571720331007398400, -10740634991327734808062288020480, -11849338081609930620684725760000, -9863191346038395947857039564800, -6227565163414305616138641408000, -2972223479795858037721939968000, -1058932044598089625365027225600, -275063366185253488873046016000, -50069907214348304693329920000, -5973181462148647621754880000, -412190432776033822310400000, -12172284946927463694336000, 0, 0, 0, 0],
      [699053619999045038539170241, 7328945034508093773132976200, 35310322768532790044739759240, 103548473521348312189817011200, 206332573564878792511973875200, 295300874900019112990422036480, 312806346505765703204015001600, 248981006407918428834398208000, 149591270725840716985884672000, 67534283818006769224581120000, 22592785343818944970004889600, 5459501416340448796999680000, 913413697660673473904640000, 98539855236921355665408000, 6010337276116133216256000, 151610394695197261824000, 0, 0, 0],
      [-22550116774162743178682911, -229394535561490050957672030, -1069899102696706245108331200, -3029243874049357992680016000, -5810031329899747855984934400, -7975246935344031436131118080, -8068495147309740762178560000, -6102829044490770300893184000, -3463067067599226144772915200, -1465488067047507938289254400, -455175321749895428230348800, -100860910982388279410688000, -15218058543081034088448000, -1446300795687030226944000, -75044697789337436160000, -1520999116522389504000, 0, 0],
      [727423121747185263828481, 7157649721002568725614400, 32203144833653122992264000, 87678484334975071795246080, 161119465472188962299957760, 210981842616946393596764160, 202571489208990152118067200, 144502484631114562515763200, 76735154233426209634713600, 30091992906118538723328000, 8551946079679360322764800, 1704605576177186242560000, 225887704809077735424000, 18194913366512762880000, 755014774428794880000, 10969567664799744000, 0],
      [-23465261991844685929951, -222541098663697522335030, -961925706335910828403080, -2506736638809655610270640, -4389468962641618593628800, -5448263116134799263663360, -4926643520331271939200000, -3283700074420686330009600, -1613063536179681890304000, -577623338430999404544000, -147315092591578860748800, -25717183362377515008000, -2878605415722516480000, -184656174435532800000, -5463358895554560000, -42849873690624000],
      [756943935220796320321, 6890785538174952852600, 28480878195074524019640, 70649352229508719430400, 117125413440583014230400, 136738286687712997647360, 115361988767211157171200, 71010839800640323584000, 31792673291295780864000, 10194300950219882496000, 2271225562630933708800, 333880859563130880000, 29651219888209920000, 1349771021254656000, 21424936845312000],
      [-24417546297445042591, -212353763767296606030, -834628622577415520400, -1957960321699836636000, -3049320248686388476800, -3316821010314878626560, -2580293082153346560000, -1445033195404710912000, -578142810988027084800, -161561661260577177600, -30225966136727961600, -3513466466205696000, -220498308366336000, -5356234211328000],
      [787662783788549761, 6507720008746210800, 24163424530834134000, 53188451355925966080, 77078148528007186560, 77195321080891453440, 54546666343974604800, 27246658894892236800, 9479751244650086400, 2218857218113536000, 327243592669593600, 26781171056640000, 892705701888000],
      [-25408476896404831, -198119506960485030, -689484382812613080, -1410474296111921040, -1879424583535699200, -1707046678243146240, -1073985935742720000, -465583061854310400, -135361483665408000, -24907418984448000, -2577687714201600, -111588212736000],
      [819628286980801, 5983815805209000, 19331020009880040, 36314711034201600, 43820500813689600, 35380745730570240, 19282685322700800, 6970278002688000, 1589135708160000, 204578390016000, 11158821273600],
      [-26439622160671, -178987142772030, -530347407861600, -901027137192000, -965036935699200, -673806340247040, -305608343040000, -86431048704000, -13749261926400, -929901772800],
      [852891037441, 5289669367200, 14156913540000, 21317895406080, 19713367215360, 11433917214720, 4048947302400, 797058662400, 66421555200],
      [-27512614111, -153941067030, -364687543080, -473440771440, -363077769600, -164105061120, -40360320000, -4151347200],
      [887503681, 4390205400, 8954140440, 9625324800, 5742172800, 1798917120, 230630400],
      [-28629151, -121770030, -205354800, -171444000, -70761600, -11531520],
      [923521, 3243600, 4242000, 2446080, 524160],
      [-29791, -81030, -73080, -21840],
      [961, 1800, 840],
      [-31, -30],
      [1]
    ]

private def certificate32 : List (List ℤ) :=
    [
      [1267650600228229401496703205376, 14244068481987555723198899683328, 73945699240189812622814910611456, 235086384176497001378549055356928, 511438716443997973051673695027200, 805785128381254169040568742707200, 948855072617221731097189603737600, 849465996875823044782691020800000, 582295016133151685086003648819200, 305307812338406879805249788160000, 121345335909127565426482671744000, 35899275196167189131192579712000, 7665854005263762917446821984000, 1123090008272354266897072320000, 103314741760818643017362400000, 4973675447000558856317760000, 68625934288032203262180000, -794115547793661468375000, 22095225985443473362500, -748405257453791437500, 20149372316063615625],
      [-39614081257132168796771975168, -433867732100548616349965615104, -2191554821759782241023782420480, -6765938614960880033496420384768, -14262093794582332175594299392000, -21716225959357296772813629849600, -24640716373535924943405168844800, -21182910321035581714332934041600, -13886596292221674746396485632000, -6929204853934411329235893120000, -2605472733998351512201338432000, -723907512218532249697785696000, -143835799412121583770843840000, -19373235397917196750194240000, -1612141192808164816597800000, -68625934288032203262180000, -809254059062896006560000, 7569255634617269092500, -153135229602083478750, 2878481759437659375],
      [1237940039285380274899124224, 13183053029423394260936425472, 64615938710946564552022360064, 193127241144820107330454487040, 393079698581742895513872384000, 576154222362600462545207500800, 627073885196065761497790566400, 514917027906129569215272960000, 320812926113592004358552832000, 151215068730752233132685760000, 53306403374881040123035296000, 13753707509484080834439744000, 2506553978345607032610768000, 304559591582991253653144000, 22335808723302137083020000, 809254059062896006560000, 7672880977957024830000, -51812671669877868750, 575696351887531875],
      [-38685626227668133590597632, -399459953878856070654263296, -1893985716016419232251740160, -5461139492783722617679134720, -10689633802589576252995584000, -15013302041047282214832230400, -15589727116703641749315686400, -12150678482708909776570828800, -7140711994221283634803046400, -3150313486959498472188576000, -1029360670367296665381984000, -243074013544381751523792000, -39860982055771408612080000, -4255452865431898894764000, -264636099035660652300000, -7672880977957024830000, -52196469237802890000, 191898783962510625],
      [1208925819614629174706176, 12066108449026752207945728, 55145306106951550650761216, 152777547226770413465714688, 286258130080013163181363200, 383152956782135430075494400, 377175751213939885886515200, 276907733869113996929280000, 152080032402896605437830400, 62079500065432099330080000, 18527264126389947840912000, 3927410815409232527376000, 564285589636039483212000, 50908956329937085380000, 2522829346493806350000, 52196469237802890000, 191898783962510625],
      [-37778931862957161709568, -363165385375836006498304, -1593339640394725230796800, -4221437574465878162853888, -7530091279931925379584000, -9543675333804597561139200, -8837928460202166855129600, -6054838506959601482323200, -3071736111536461264896000, -1143104170884655739760000, -305575825407451935336000, -56607673592726123868000, -6852065912688046050000, -490749156853460505000, -17270890556625956250, -191898783962510625],
      [1180591620717411303424, 10885568171119875203072, 45630648694008887496704, 114977309989524546170880, 193985772091408821888000, 231000117077372484441600, 199346300078867234092800, 125958822525618001920000, 58152258037559702016000, 19344307165804300680000, 4508319354333002208000, 701616069506309958000, 67190160891407053500, 3403005102268521750, 63966261320836875],
      [-36893488147419103232, -324729001284996100096, -1293339559169428592640, -3079120841998075929600, -4875322960060705152000, -5403076772544375724800, -4294084392771767193600, -2465067725719690291200, -1015381668770310441600, -293827295303546004000, -57380376282242013000, -7043193040164781500, -475177941240502500, -12793252264167375],
      [1152921504606846976, 9632947821406128128, 36213716869594674176, 80821172558423835648, 118949735254171219200, 121237857349928985600, 87404469421162924800, 44687933706533040000, 15980424734953047600, 3865780305660735000, 593769359054371500, 51173009056669500, 1827607466309625],
      [-36028797018963968, -283868503793941504, -999340366413227520, -2070730102510257408, -2799228445475616000, -2584345595635900800, -1656660595640450400, -733965688298026800, -218938002117912000, -41550733849432500, -4467484917645750, -203067496256625],
      [1125899906842624, 8298853556060672, 27095486188838144, 51505845208139520, 62982596469672000, 51624812583338400, 28626976569517200, 10558507415400000, 2465211003507000, 326612056916250, 18460681477875],
      [-35184372088832, -240271267376896, -718843551246720, -1234502666326080, -1338334575480000, -947414424877200, -436563682354800, -125766525036600, -20448754867800, -1420052421375],
      [1099511627776, 6872880230528, 18554643734336, 28212587903808, 26375828245200, 15489562510800, 5564143481400, 1113766605000, 94670161425],
      [-34359738368, -193590944704, -462160940640, -605163173328, -468614538000, -214155824400, -53343558450, -5568833025],
      [1073741824, 5343498272, 10971410384, 11882118960, 7148398500, 2261029950, 293096475],
      [-33554432, -143443696, -243269400, -204378660, -84955500, -13956975],
      [1048576, 3697928, 4858196, 2815668, 606825],
      [-32768, -89404, -80910, -24273],
      [1024, 1922, 899],
      [-32, -31],
      [1]
    ]

private def certificate33 : List (List ℤ) :=
    [
      [2345734188103679287078463273601, 26783098548553552080677130752000, 141497724793994937144475765296000, 458614896221745478347496535808000, 1019327115444589126525505368711680, 1644876551243082390479065727631360, 1989923781116363025700713270804480, 1837147976732762315677006272921600, 1304866797121094640564842584473600, 713260194795943823777118289920000, 297962428316926383657860884070400, 93703238357408162240028003532800, 21623161660055830728668086272000, 3513592781577220477943808000000, 375443766798738026680811520000, 23254585283114198806560768000, 616858429695642317094912000, 0, 0, 0, 0],
      [-71082854184959978396317068897, -790595071439833315225644662816, -4061374918993101299576083634880, -12773940684812542294791340519680, -27488186305578521074437220608000, -42833046952573821073590105784320, -49885559436178045813415759216640, -44180883579431652600457425715200, -29977111334783817279800524800000, -15575094229293516486687326208000, -6147008392832088680326024396800, -1812648876674827097828700979200, -388519210367506638931230720000, -57919871233881052356280320000, -5584907879090342508625920000, -304984588917609590685696000, -6889251860423135723520000, 0, 0, 0],
      [2154025884392726618070214209, 23279556230298905272496703488, 115965111451177039358661466560, 352848798673317970101808128000, 732564701602890154071608371200, 1097891048439324233733543690240, 1225331255738710127203704668160, 1035487287613550002967543808000, 666961185749406895669690368000, 326914350486867077064818688000, 120785191231996123186043289600, 33020598353715783599652864000, 6479247425594311437189120000, 869413118446651551252480000, 73685833682086640222208000, 3413751396421009932288000, 61749067581115858944000, 0, 0],
      [-65273511648264442971824673, -683574317985627196690268192, -3291651100400283567515635200, -9654909920818890007828531200, -19261481746463960554722662400, -27635455935834312192182599680, -29397677388112155189318451200, -23554407360595099956903936000, -14293050191687946849730560000, -6548369827990661831275315200, -2239077972317450580629913600, -559242062355125148372172800, -98536311338117772607488000, -11588946820244195770368000, -830430552124293120000000, -30676395974612484096000, -396275631890890752000, 0],
      [1977985201462558877934081, 20008993275445977825689600, 92806251797824283887756800, 261345735943696668850790400, 498659704477113886584084480, 681201001234068648441937920, 686250255283935472552181760, 517336960785073184518963200, 292999111620978207552307200, 124025602803667367362560000, 38670733312777495196467200, 8653932963799564183142400, 1332997966680236752896000, 132137583828900249600000, 7521009830178324480000, 197452217966395392000, 1371195958099968000],
      [-59938945498865420543457, -583578936112331753816096, -2596513231532907974940480, -6986791313362046131572480, -12680125213188027486528000, -16385999831198086468055040, -15512298047503693821665280, -10899526307105226741350400, -5694566946652007424000000, -2194168777149016571904000, -611720802514712553062400, -119389393965728504217600, -15456003002550190080000, -1212794258356961280000, -48848856007311360000, -685597979049984000],
      [1816331681783800622529, 16950203945008068835328, 72000245282160893444160, 184103127609686707968000, 315737755813446923174400, 382969290942406970081280, 337474935560511451422720, 218422505047105142784000, 103703638576712638464000, 35660703994774290432000, 8651611275990191308800, 1415459877622382592000, 144600469591818240000, 7998643088916480000, 171399494762496000],
      [-55040353993448503713, -489964923136055377952, -1975906813382042486400, -4769545808703315494400, -7669182591486428812800, -8648213423770986024960, -7010201916073798041600, -4116761406612062208000, -1741290191629148160000, -520004061913861324800, -105504185322779443200, -13582695795366297600, -974834626461696000, -28566582460416000],
      [1667889514952984961, 14083627698630963200, 53565447669762537600, 121100491627776460800, 180822792366569633280, 187324626390144122880, 137574292166220349440, 71856608594087116800, 26345366878563532800, 6565212790456320000, 1045477404337766400, 94269722119372800, 3570822807552000],
      [-50542106513726817, -402138073877151776, -1431079498394758080, -3001120950841601280, -4111745905787520000, -3854031506575810560, -2513599953407262720, -1136032080312729600, -346869966643200000, -67686221611008000, -7528484752588800, -357082280755200],
      [1531578985264449, 11391211172538368, 37563557352365760, 72197827591680000, 89384095536153600, 74296226682961920, 41861093637242880, 15726853029888000, 3752153653248000, 510117543936000, 29756856729600],
      [-46411484401953, -319549795860512, -964726326777600, -1673536683033600, -1834885671091200, -1315607416381440, -615130022707200, -180223819776000, -29889699840000, -2125489766400],
      [1406408618241, 8856281292800, 24104754758400, 36985316659200, 34930697518080, 20750898954240, 7552868843520, 1535075942400, 132843110400],
      [-42618442977, -241693261856, -581170927680, -767130766080, -599411904000, -276739706880, -69742632960, -7380172800],
      [1291467969, 6463428608, 13354071360, 14563584000, 8830348800, 2817884160, 369008640],
      [-39135393, -168099872, -286588800, -242188800, -101337600, -16773120],
      [1185921, 4198400, 5539200, 3225600, 698880],
      [-35937, -98336, -89280, -26880],
      [1089, 2048, 960],
      [-33, -32],
      [1]
    ]

private def certificate34 : List (List ℤ) :=
    [
      [4261655511456885005249781170176, 49401081035272817461925786419200, 265344813046967000613533922361344, 875798583905963200206598616383488, 1986088885954575670010755476946944, 3277474450621245863956365498777600, 4065916927308938941054803163545600, 3862288434079957188281686393651200, 2834443896913564131220202362060800, 1609433928618699145716962208000000, 703317556105653007609059505536000, 233578733835103610901992972928000, 57695416279692603274690315488000, 10241752474751125122941065920000, 1236796323223935180463716960000, 92486504600422022758187520000, 3541507001570238313002390000, 37554446178387517804425000, -315239808366574704112500, 5699393883686565562500, -94989898061442759375],
      [-125342809160496617801464152064, -1414524010405513408577420918784, -7383152290813202831587795795968, -23631684552585011360376876367872, -51847438578260783203099223654400, -82553686923530261828286871142400, -98508278548533769045645687603200, -89680729228037401916156347699200, -62806113421158527489623986432000, -33858125028687761149584652416000, -13960405762524042168949265664000, -4341121576857588558804376608000, -994307893425912912784217280000, -161622679239738613485388800000, -17572928090960814344332560000, -1155466036404487759131180000, -37554446178387517804425000, -319090065567998517292500, 1925128600711906590000, -18997979612288551875],
      [3686553210602841700043063296, 40402117326738113514874994688, 204356221789477377087555698688, 632334075738934550887062896640, 1337477635896521166505712517120, 2046531084421551361068502425600, 2338093800310822170048642355200, 2029037971075506817256742912000, 1347466220595772108985881728000, 684449954909977206051541440000, 263832602776741719869724576000, 75941478396662183374829760000, 15895163106262889566108992000, 2320776410421575923800984000, 221248869668297146287612000, 12305422015750506923280000, 319090065567998517292500, 1937793920453432291250, -6332659870762850625],
      [-108428035605965932354207744, -1150749754741913679599566848, -5622765979749268433998970880, -16759780797364491653610455040, -34037059783372303533008855040, -49816857909885157197636710400, -54195730381066525204681728000, -44546381653655489397921331200, -27838053843128767245854246400, -13200189973549260179501203200, -4702125226678772655514752000, -1234487537486511571094832000, -231580019391126228406584000, -29569529487679983517716000, -2377027209089543610600000, -105071492575697217570000, -1937793920453432291250, -6332659870762850625],
      [3189059870763703892770816, 32672211843959732848066560, 153664247086217223856963584, 439411343995149720062803968, 852805903673202349665890304, 1187362929918962435666227200, 1222108317860472235652659200, 944105348929278622460774400, 550002900748470745505529600, 240633791301578594119200000, 78044168368220981694768000, 18326112391636567421904000, 2999278308312398676564000, 322003089108549428580000, 20500930888282935090000, 641709533570635530000, 6332659870762850625],
      [-93795878551873643905024, -924279620367121956225024, -4167052628494548107132928, -11377386348885993748426752, -20985248932818481479168000, -27613821108270849945292800, -26681383289556485768678400, -19189814992429621065926400, -10299800882905996958496000, -4096073518261040364048000, -1185933256736098302432000, -242415004505607457524000, -33271325875071664380000, -2820144529113056145000, -126653197415257012500, -2110886623587616875],
      [2758702310349224820736, 26038826378924923035648, 111994967024929183100928, 290340439470108837089280, 505617579504828572221440, 623890900860422318323200, 560540571353035111238400, 370923149700794186496000, 180681168810605967504000, 64030853030046182280000, 16105032948957540588000, 2754131347429952490000, 297588105334218699000, 17731447638135981750, 422177324717523375],
      [-81138303245565435904, -730039449119414489088, -2978791470074244464640, -7284124529926990986240, -11882546815261531368960, -13617801269953501420800, -11242324642913844480000, -6741716609980172620800, -2921586290054593761600, -897742881194880520800, -188492123645309484000, -25311145003410766500, -1916551029670026750, -60311046388217625],
      [2386420683693101056, 20352736454923192320, 78261887999054183424, 179090349212657845248, 271042591789221905664, 285072353134289740800, 212984569128417292800, 113452032914170473600, 42555425815853042400, 10893790145336175000, 1791805104661918500, 168139886900485500, 6701227376468625],
      [-70188843638032384, -563640769214628864, -2026300805113356288, -4297415209441804032, -5962014659011276800, -5667582777458659200, -3755916602130369600, -1728889213471635600, -539251708882887000, -107906943395443500, -12371496695019000, -609202488769875],
      [2064377754059776, 15484884479083008, 51542312875392768, 100096004859121920, 125362404915960960, 105563443939984800, 60361699614123600, 23064676078752000, 5612381299255500, 781028831756250, 46861729905375],
      [-60716992766464, -421288241180928, -1282745913292800, -2246299049058240, -2488935791976480, -1805835380857200, -855794811564000, -254649251795400, -43002528619050, -3124115327025],
      [1785793904896, 11323657572480, 31057084284864, 48058700171328, 45821187975024, 27512736728400, 10136448491400, 2089191673800, 183771489825],
      [-52523350144, -299699594304, -725546562048, -964923209712, -760317742800, -354366381600, -90273714300, -9672183675],
      [1544804416, 7772532768, 16153268208, 17731372560, 10829641680, 3484389150, 460580175],
      [-45435424, -196036368, -335871360, -285396540, -120151350, -20025225],
      [1336336, 4748040, 6289404, 3678708, 801009],
      [-39304, -107844, -98208, -29667],
      [1156, 2178, 1023],
      [-34, -33],
      [1]
    ]

private def certificate35 : List (List ℤ) :=
    [
      [7609583501588058567047119140625, 89485438329234447759467149739408, 488227168971170389389981586523264, 1639315404356547303131211929272320, 3788490606305497277982381475269120, 6384363383882689892567473582080000, 8108243205909979678777594269204480, 7908852998004515004234487336796160, 5982126796948523834479470841036800, 3517378402386456180079212625920000, 1601360390756060443642269007872000, 558560132173152234846568002355200, 146533811746914554249910996172800, 28082716193355665297092116480000, 3757127677614993790237409280000, 325922599817762327809228800000, 16032328113911454744182784000, 326219694652090314915840000, 0, 0, 0],
      [-217416671473944530487060546875, -2487674893912737385542639125626, -13181341044063315904923133371072, -42892247346022338827017859591040, -95833617800624881141699311360000, -155707572842657719315331659468800, -190054845986356278922158019215360, -177506970776413184187952900669440, -127999335864224218458969096192000, -71375903342965896930456993792000, -30623062484573739516997140480000, -9987481337624606277585233510400, -2425821426856298083535290368000, -424944658310298273526579200000, -51081487304658228860682240000, -3886735197962590929027072000, -161795774020363676024832000, -2628146611362962866176000, 0, 0],
      [6211904899255558013916015625, 68983943252668133729378624072, 353995318063804375018807012928, 1112840958762351985394953420800, 2395335961306630575949652428800, 3737153513947412973625627852800, 4363615723983407285006215249920, 3881305945179915424657912627200, 2651221945296100524516360192000, 1391406372213887499362500608000, 557370701943435968479808716800, 168022423878192516835993190400, 37232030937998898318488371200, 5847149881145476704632832000, 614898322213487889088512000, 39469052936332718899200000, 1306520758344266809344000, 15105094674429247488000, 0],
      [-177482997121587371826171875, -1907561253046489790523902434, -9450108321494087152323939840, -28597852038535495545697766400, -59059114971393951876670924800, -88064660987646808993287352320, -97828863490429733442057338880, -82336711828117204234888151040, -52867774143881917885189324800, -25869790448471351613476044800, -9563603651192956177612800000, -2625536366268548488416460800, -520508594797846950680985600, -71340437018556355313664000, -6310689437862435225600000, -320983261831621509120000, -7529237005926924288000, -46620662575398912000],
      [5070942774902496337890625, 52580278748478936819261248, 250565787146540683035728384, 726926842211699139814686720, 1433524569980236146735544320, 2031720886726426767126528000, 2133372269956325697000898560, 1685834375670382804803256320, 1007951927919697988901273600, 454509161524516930191360000, 152763804453379019636736000, 37449469532403247192473600, 6464996400818907670118400, 743385890040808734720000, 51943188219423621120000, 1864826503015956480000, 23310331287699456000],
      [-144884079282928466796875, -1444067274329071786308106, -6592117237677754383028032, -18247011209702293390477440, -34170676152169330807488000, -45731332270800966645273600, -45035665019874021631057920, -33097606915864491853332480, -18210515242232007991296000, -7454111009667105079296000, -2233201886580355891200000, -475741778482943439667200, -68735914456689672192000, -6225193941545779200000, -305948098151055360000, -5827582821924864000],
      [4139545122369384765625, 39494628489954930432632, 171880294387070858360768, 451400082003109228953600, 797461994669713792473600, 999892816375536321638400, 914705975080919561379840, 617813117337345785856000, 308118573446583803904000, 112233922801682153472000, 29163941450229429043200, 5188199859979341004800, 588865103357961830400, 37393656440684544000, 971263803654144000],
      [-118272717781982421875, -1074950184405076608754, -4434899628584142157440, -10977692867089136697600, -18151355347822887590400, -21118303093285649771520, -17733334819220172472320, -10841892919738190069760, -4804248160622105395200, -1515144465322603315200, -328108667004518400000, -45744501685852569600, -3630098466157363200, -121407975456768000],
      [3379220508056640625, 29092626882762146288, 113030179623733983104, 261613361323348869120, 400969675213671083520, 427723661509208064000, 324694214913007779840, 176124771031048519680, 67460670526375526400, 17697199755755520000, 2996898060828672000, 291379141096243200, 12140797545676800],
      [-96549157373046875, -782119864608440986, -2838785288911737792, -6084475953655059840, -8540901796715904000, -8226408591783782400, -5533061248269434880, -2590353503291473920, -823873708449792000, -168674882568192000, -19873329315840000, -1011733128806400],
      [2758547353515625, 20858462260269992, 70042403115583808, 137351857247846400, 173890733102822400, 148209981244416000, 85913986887106560, 33345037703577600, 8261734440960000, 1174333095936000, 72266652057600],
      [-78815638671875, -550870622588674, -1690791715895040, -2987176061068800, -3342585310848000, -2452110526494720, -1176666706575360, -355160483758080, -60974987673600, -4516665753600],
      [2251875390625, 14372935130528, 39705090055424, 61931839979520, 59573844126720, 36127623168000, 13461032632320, 2810369802240, 250925875200],
      [-64339296875, -369254516266, -899643404352, -1204915098240, -956897088000, -449931955200, -115768074240, -12546293760],
      [1838265625, 9295560152, 19425338048, 21453619200, 13192435200, 4277145600, 570286080],
      [-52521875, -227570194, -391712640, -334560000, -141657600, -23761920],
      [1500625, 5349968, 7113344, 4177920, 913920],
      [-42875, -117946, -107712, -32640],
      [1225, 2312, 1088],
      [-35, -34],
      [1]
    ]

private def certificate36 : List (List ℤ) :=
    [
      [13367494538843734067838845976576, 159352182979269858595308634112000, 882396050520339180619445600256000, 3011201518247778262954854387548160, 7083986699059607202307478208184320, 12175452986619924601192546992783360, 15806226574479542482611740196864000, 15802579911229758154510850985984000, 12292130183939151228429302932992000, 7463607616826062708191648503040000, 3527557099219429796958217363584000, 1286238273845163258548008080000000, 356076744823270665814764624480000, 72980947048720623436471147200000, 10655970957935579700903679200000, 1043464179757044219669855360000, 61884163680326571931647300000, 1814698411353569848231125000, 13897022086389075696562500, -75358652462077922437500, 664929286430099315625],
      [-371319292745659279662190166016, -4304588462740346582562705244160, -23135769726559616981089885224960, -76466421890814337884702264852480, -173802159436642550130396875980800, -287799795455022144141224282357760, -358801320337666203295047214080000, -343188615611974339942034775552000, -254258462804384504482328632320000, -146260934641264284612633582720000, -65070075644871059908965403584000, -22156224226578382850966216160000, -5670485823145974062683651200000, -1060560299411490874695098400000, -138866032904020228580974200000, -11900324904817103267172660000, -595634789060263898946000000, -13897022086389075696562500, -75801938653031321981250, 221643095476699771875],
      [10314424798490535546171949056, 115987752788034642307255500800, 603380433892327305779701678080, 1925387614671739713517717094400, 4213068521827217801370824294400, 6694113283295663980931231784960, 7977020343969775157156934144000, 7259870350030432333064785920000, 5090059272687271274398406400000, 2752767136678118355503547840000, 1142064645083940491587818144000, 358946753594233962653496000000, 83681502201744379015683600000, 14006377519230270552257880000, 1601079403868474201331660000, 115461512956297309641840000, 4581806069694337684200000, 75801938653031321981250, 221643095476699771875],
      [-286511799958070431838109696, -3116465876161828740968284160, -15641783124343342416492134400, -48016411260569869953548697600, -100735449831096127597068288000, -152856005302156482146553384960, -173150842142327629312212480000, -148972771852586220858359040000, -98081553189148031818643328000, -49400979226905875052740256000, -18890499889158788480702112000, -5399232518346581103068880000, -1124289955269902056315680000, -163918801126134793278540000, -15726274216657632728100000, -896265573282313424190000, -25119550820692640812500, -221643095476699771875],
      [7958661109946400884391936, 83468021685697197353369600, 402729325272354215744716800, 1184393405904229642182082560, 2371001466424052427635281920, 3416883296488733330784645120, 3655364988754554001774848000, 2949971686874158128069888000, 1806607388239535556458784000, 837524380575261082223520000, 290786588711209380181392000, 74102406262745742882000000, 13413222821183949904140000, 1637335009311134433300000, 123782391607177853550000, 4964805338678074890000, 73881031825566590625],
      [-221073919720733357899776, -2227365720455044994908160, -10288320515541804091023360, -28848515664081123845345280, -54799804005917851290009600, -74511099551113513305937920, -74691145832363173713600000, -56003424214991142393504000, -31526773986236078309760000, -13250870824265310796560000, -4095111543668693539992000, -905409507693952841580000, -136908268430213580300000, -13134405657878505000000, -696592585783913568750, -14776206365113318125],
      [6140942214464815497216, 59189198322022836838400, 260471155341095327354880, 692463661616905623244800, 1239941350679556721996800, 1578180118567903146616320, 1468193452840233127008000, 1010680672712080930560000, 515123992964118938400000, 192417497663725053720000, 51500880211585476672000, 9492593180012192250000, 1125379757504590087500, 75522832532801403750, 2110886623587616875],
      [-170581728179578208256, -1565259936345223516160, -6525549295053217228800, -16339054449008529638400, -27361027559225334374400, -32285860556493043019520, -27543622455329460480000, -17144425283613788160000, -7754553100411469352000, -2504499375328174224000, -557774426937907179000, -80426912567398897500, -6652491177367035000, -234542958176401875],
      [4738381338321616896, 41159311455999027200, 161477875531414041600, 377774676917823144960, 585912926021730827520, 633315828996396564480, 487946947100814432000, 269165704558866192000, 105103665233763966000, 28196096438147715000, 4902549218087251500, 492048164006437500, 21322087106945625],
      [-131621703842267136, -1075075053574108160, -3937512461358389760, -8523726353857102080, -12097316491424102400, -11795703220305607680, -8043931941382260000, -3825239541230646000, -1238681743396020000, -258952406312407500, -31272394423520250, -1640160546688125],
      [3656158440062976, 27856162005056000, 94320597349735680, 186659594533843200, 238721008926523200, 205778306895749280, 120811427874522000, 47571668187120000, 11983835573325000, 1736640578846250, 109344036445875],
      [-101559956668416, -714751868284160, -2210430803011200, -3937874654683200, -4447237283596800, -3296265393793680, -1600199709570000, -489412493955000, -85308660013500, -6432002143875],
      [2821109907456, 18118030044800, 50391744110400, 79191019575360, 76810632711120, 47014550407440, 17701497891000, 3739911021000, 338526428625],
      [-78364164096, -452214244160, -1108396064160, -1494358052880, -1195508899200, -566761928040, -147185403750, -16120306125],
      [2176782336, 11059613600, 23232150480, 25805379600, 15969746100, 5214568590, 700882875],
      [-60466176, -263038160, -454746600, -390274500, -166135200, -28035315],
      [1679616, 6007400, 8015700, 4726260, 1038345],
      [-46656, -128660, -117810, -35805],
      [1296, 2450, 1155],
      [-36, -35],
      [1]
    ]

private def certificate37 : List (List ℤ) :=
    [
      [23122483666661158726686253786801, 279232202971315802873504423631168, 1568104780293074294589583253210256, 5433862481069373901471221164648448, 13000064984405689266426625685706240, 22761615773636139745257978609008640, 30163744024563566437023199573278720, 30859507226911880432325956861952000, 24636903191493676834920594177392640, 15410083285540371036508385181696000, 7537793832690712808714963936870400, 2861623966174237680378079032115200, 831440448675243627950694098534400, 180848775431307676246597435392000, 28482498976866886134666362880000, 3086779847359843754292805632000, 212108296584988085144518656000, 7978511007033528523161600000, 117030916849772380815360000, 0, 0],
      [-624931990990842127748277129373, -7335275751304156750701898484964, -39960769840870695911082384991560, -134036059553597149429567253061888, -309620110268888785639296830822400, -521935284670639027679913605406720, -663737064925078068693817833308160, -649122507335217686246709950545920, -493152763338994654166332155494400, -291948843092656734377986424832000, -134277332766052446465365193523200, -47545776127826569128815729049600, -12753814068128589242097991680000, -2527546055796782303765594112000, -356337602099895899667824640000, -33725575794382365278601216000, -1950968363738778694582272000, -58212517359471248277504000, -605882130829884260352000, 0],
      [16890053810563300749953435929, 192206680403539369248673565472, 1012901294156071435049317689864, 3278168327116221403483518935040, 7285346912255246328785905612800, 11775761893610819647181786972160, 14302690227647870314683654881280, 13298171385724730378013140582400, 9552047278716694564287764889600, 5310941974648570689064796160000, 2275316307198716121305815449600, 742714347509807412528178790400, 181216400230098882054114508800, 32086295730508701737838182400, 3941627199423209143271424000, 313222599856670304632832000, 14326552919751373357056000, 302101893488584949760000, 1678343852714360832000],
      [-456487940826035155404146917, -5022088986680060104403550756, -25519705109362102772715059520, -79404443987633358540536678400, -169076330780215364571372595200, -260800912287584794043827937280, -300874660326826626781765140480, -264225197299169188489164226560, -178052044673093924644102471680, -92100056904562747167512985600, -36324428406858039546504806400, -10768232866671918652273459200, -2343164622822463147868160000, -360756386967194905765478400, -37118147750140009512960000, -2325345407935746932736000, -74896094427378352128000, -839171926357180416000],
      [12337511914217166362274241, 130798244507664060438905088, 638562569578834082357342016, 1902272314874537674358120448, 3862350390826870149676861440, 5653892642386386290847252480, 6154938064991223328789463040, 5065507988668688199922483200, 3171946139161084964086087680, 1508480743228476204515328000, 539516178161498109719347200, 142398267739196593117593600, 26891451882593141863219200, 3459905852370654855168000, 279898802937051217920000, 12307854919905312768000, 209792981589295104000],
      [-333446267951815307088493, -3394119396039963125249124, -15853409397378040487844600, -44998813359949689637003008, -86633999656151015881612800, -119560764889413253561559040, -121854327114659149447557120, -93087136431168200573091840, -53525197032161169118003200, -23051410662381727481856000, -7328869778742765590937600, -1675756751954156244172800, -263912104248842649600000, -26632781944049369088000, -1507887055173058560000, -34965496931549184000],
      [9012061295995008299689, 87705291125261223613152, 390043318155126026818104, 1048949263838246992865280, 1902259370379434692953600, 2455463056251447487365120, 2320491506084860591042560, 1625884360223110712524800, 845511481297749211545600, 323220054548775960576000, 88876988050870488268800, 16914996209348562124800, 2084781332150983065600, 146855087112506572800, 4370687116443648000],
      [-243569224216081305397, -2255337115813779903396, -9495813824771439700080, -24034942627276158789120, -40731416950384480320000, -48703088208914149570560, -42168448506123708088320, -26688765046788770365440, -12302792869923631595520, -4061273534226490982400, -927886143223155916800, -137921194518537830400, -11837277607034880000, -437068711644364800],
      [6582952005840035281, 57667166960101103808, 228337277216000065776, 539617734076263118848, 846306376830916784640, 926167024357351096320, 723524234913303183360, 405399278646499737600, 161143273319077969920, 44126740412891136000, 7859106811242086400, 811699035910963200, 36422392637030400],
      [-177917621779460413, -1464632359315443684, -5410296272705302440, -11822201720957852928, -16953114662144179200, -16721474585826447360, -11550635827272622080, -5573218208345948160, -1834879654069862400, -391007754289152000, -48292190237491200, -2601599474073600],
      [4808584372417849, 36900666340240032, 125929503549610344, 251369600237752320, 324552643276262400, 282740762003374080, 167975040607395840, 67035531902976000, 17147521533542400, 2529332822016000, 162599967129600],
      [-129961739795077, -920629820217636, -2867517868551840, -5148678336906240, -5865251488588800, -4389397048995840, -2154028693340160, -666906228817920, -117884976168960, -9033331507200],
      [3512479453921, 22690873139328, 63516005509536, 100521489051648, 98262304035840, 60668612444160, 23065790791680, 4927271731200, 451666575360],
      [-94931877133, -550666444644, -1357374133080, -1841468283648, -1483388121600, -708657223680, -185628119040, -20530298880],
      [2565726409, 13094294112, 27641458584, 30869084160, 19217779200, 6317015040, 855429120],
      [-69343957, -302797476, -525646800, -453173760, -193881600, -32901120],
      [1874161, 6723648, 9001296, 5326848, 1175040],
      [-50653, -140004, -128520, -39168],
      [1369, 2592, 1224],
      [-37, -36],
      [1]
    ]

private def certificate38 : List (List ℤ) :=
    [
      [39415944008219710658556042674176, 481896315183455566928268138905600, 2742585065296990018615741349888000, 9642775547591353488566662889472000, 23438948225020520302029617154293760, 41762199066038962227348220377169920, 56423967856509564157856475954216960, 58983486654071145149269822255104000, 48245296020508455419769026586624000, 31019022201384942686848074988800000, 15660397000187479542351121508736000, 6168506196912193169659773781632000, 1872365700892160707442512823520000, 429458252043733636984860600000000, 72276633274228819274429791200000, 8540625800814764151214399680000, 661756436084147279084879670000, 29972591889666271586866125000, 632609290247686954890187500, 3116301922402398792562500, -8200794532637891559375],
      [-1037261684426834491014632701952, -12319934246101741410020186914816, -67981981373042031448971611996160, -231230317571280201585956240424960, -542360279343694468428832456704000, -929776820181136522961145683312640, -1204615142754572232227136250183680, -1202837836883618305982975666688000, -935455716917510653734572102400000, -568722607305860947921103041920000, -269703747854228973991675761792000, -98971405211893788237580364448000, -27699615908125277419914811200000, -5780270436508752543830671200000, -869365847263254129229240800000, -89541646930684623518904060000, -5827484594892485742091875000, -208792228800960719101687500, -3116301922402398792562500, -8200794532637891559375],
      [27296360116495644500385071104, 314165803383094515652942757888, 1676064066312756570621135749120, 5497506355717476086108086272000, 12397919410548423658649392742400, 20365612759829722745011189063680, 25182446086121912235070544056320, 23886528530440437504425502720000, 17548434578062754142399342720000, 10010274058327155546535842240000, 4417141152556278811527486624000, 1492500351152315527600818240000, 379436474345753178993038400000, 70633022501163434743431000000, 9240259975045634705149980000, 797413394409238896569280000, 40931805671302244351152500, 1033300111112374336481250, 8200794532637891559375],
      [-718325266223569592115396608, -7988549125911734465129807872, -41072495497230760715929190400, -129441062634651905702575718400, -279508215629140486062318182400, -437852660949451737471570063360, -513862470787950589359159705600, -459998615030903032101937920000, -316748474197817472911580480000, -167927805008649430769632608000, -68139603188441090383581504000, -20882943559301061942495792000, -4728022925445517846828680000, -764060372530975227888180000, -83559587720490719838000000, -5672138115602802253410000, -204473143680438096213750, -2733598177545963853125],
      [18903296479567620845142016, 202475754337992569273876480, 999583649864735905627750400, 3014212568409863150526873600, 6202254200281157613199503360, 9213831755046363096028016640, 10195731284680722529477048320, 8546055538078540369375488000, 5463145310091411109815648000, 2660087674836489873175200000, 977663187030432377402928000, 266416836236481970415376000, 52269312992734877899860000, 7046608635451817932500000, 604689273052072258050000, 28741832266768991370000, 546719635509192770625],
      [-497455170514937390661632, -5113053139692774606094336, -24136082058102611600424960, -69303808140389905241026560, -135127871597635685024256000, -189111552811247436797306880, -195758436876040066767298560, -152170609007397445841376000, -89237331950966811612000000, -39305185193309341466160000, -12825814908753049419216000, -3023623924230008143044000, -493925294948911125300000, -52131650092997775300000, -3124112202909672975000, -78102805072741824375],
      [13090925539866773438464, 128574691519936221913088, 577528466320730700984320, 1570167773493931003392000, 2881755687310794130636800, 3769308495686943107458560, 3614888749711253956381440, 2574932927692337372160000, 1364267027911047820560000, 532778880358866861720000, 150167565663032169252000, 29423456747403829110000, 3755245981275263475000, 276121028034945843750, 8678089452526869375],
      [-344498040522809827328, -3217451778349784952832, -13674048649367300812800, -34966380252025314892800, -59926596649933645632000, -72551328315673835147520, -63692418661079246438400, -40942602548556508800000, -19208507695193096280000, -6470010937990591992000, -1513186546733940078000, -231205340807927986500, -20511847796881691250, -788917222956988125],
      [9065737908494995456, 80056096548207503360, 319767213828824652800, 762939443614815667200, 1209182463262478664960, 1338751317180784066560, 1059466657584541409280, 602330671205957232000, 243404648066185452000, 67925666430034875000, 12366604697959858500, 1310816308913149500, 60685940227460625],
      [-238572050223552512, -1978581408053779456, -7368143074910069760, -16243460066961980160, -23521173372888576000, -23451331763107691520, -16395411537716682240, -8018557615126674000, -2680810132648725000, -581432682220582500, -73299096431599500, -4045729348497375],
      [6278211847988224, 48507988046617088, 166775396861131520, 335620999079520000, 437230746714115200, 384701432442798240, 231095110067735760, 93382494309720000, 24227852887507500, 3632388579146250, 237984079323375],
      [-165216101262848, -1177638674996992, -3692883624595200, -6679869983371200, -7671825907653600, -5793517182887280, -2871928697299200, -899344869885000, -161041858188750, -12525477859125],
      [4347792138496, 28243621274240, 79539908235200, 126720406612800, 124783110088560, 77671678225680, 29799745584840, 6431301261000, 596451326625],
      [-114415582592, -666951242176, -1652841610560, -2255519795760, -1828733214000, -879943393560, -232356690720, -25932666375],
      [3010936384, 15431849888, 32727260720, 36735006000, 22998267600, 7606915470, 1037306655],
      [-79235168, -347226352, -605127600, -523931100, -225213450, -38418765],
      [2085136, 7502120, 10075100, 5982900, 1324785],
      [-54872, -151996, -139860, -42735],
      [1444, 2738, 1295],
      [-38, -37],
      [1]
    ]

private def certificate39 : List (List ℤ) :=
    [
      [66266211231824447117620880943201, 819730823738102479427757915971600, 4724871485415422187551529219248304, 16842941475497921863724638305408768, 41560919116912161422910252689554944, 75282510409994865056309580462981120, 103580741006806909271405422151761920, 110491213803111722603547099440087040, 92445491040751867878546501612994560, 60977693423321187422280025374720000, 31698535180794482452914093529497600, 12915339436911527155512956996812800, 4079321678165141776410012863692800, 981375632486643346446684782592000, 175151932980358159285339815936000, 22306145622754663991202545664000, 1910985336948851539577929728000, 100170492690104764763996160000, 2708293124809582643773440000, 25510826561258284646400000, 0],
      [-1699133621328831977374894383159, -20409830976421807142905727821934, -114003359150406775154483514790248, -392934159526790651771884812198192, -935065355227576147297094796748800, -1628639646660951056461956433121280, -2147364107418528877424838593495040, -2186389880409198871620051840368640, -1737918865692656302594141628006400, -1083022779908702322152805217075200, -528319978032654526834631009894400, -200328225430808568969976401100800, -58271338084813644859359363072000, -12736684561480947570434899968000, -2028338022053344403647365120000, -224751711357913328303210496000, -16138806583649273307463680000, -667530637641824983842816000, -12723524747427569467392000, -63777066403145711616000],
      [43567528752021332753202420081, 506872023887702608061730698888, 2735884751155699464693177418008, 9088305393560511211282326666240, 20781922020439993178582591723520, 34661447794750043486361333841920, 43586798857982505918767453552640, 42125324404066148709283921920000, 31604829565002988416144673996800, 18462691879935075095124875673600, 8371902128102790785901762969600, 2919646301468137342573215744000, 770466484088229825212527411200, 150011829557363847496885862400, 20745097033179839425884979200, 1922304558457214893817856000, 108624302284507736702976000, 3156964786955712724992000, 31888533201572855808000],
      [-1117116121846700839825703079, -12551935439392648004009567078, -65257573581073261044252371520, -208168117933455161690234728320, -455501362792562193693389690880, -724014031412868195708953210880, -863496517719340608848769024000, -786976597734531715168637091840, -552930053016270750091190599680, -299915748265577075862794403840, -124925640146907856244519731200, -39469692871987995892462387200, -9263426542428126062208614400, -1563373689490006355843481600, -180419341754523923251200000, -13123460101330629033984000, -519517353408957775872000, -7972133300393213952000],
      [28644003124274380508351361, 309823332991087068775465280, 1545826674096975044809589184, 4715454879216909398991172608, 9826026021213583642763618304, 14801146578498644359518781440, 16632015315606613584527523840, 14181767981150390478836858880, 9242070498637451243439390720, 4599533204550149928910848000, 1733419792416045140331724800, 486360976970540198028902400, 98776727393298859583078400, 13884577383370947821568000, 1254946650370231762944000, 63777066403145711616000, 1328688883398868992000],
      [-734461618571137961752599, -7619291661767130438618014, -36329490693524524257695448, -105462187746578047703925072, -208104387526551165039936000, -295103963886279634769679360, -309966826918177178184314880, -244905219251111353841786880, -146275879852642554401587200, -65783992752000653908377600, -21986312493475371692851200, -5329844240469618091622400, -899947969718998007808000, -98869677484998131712000, -6228229140932198400000, -166086110424858624000],
      [18832349194131742609041, 186585470064597951877688, 846068964891399942574248, 2324116452735468171406080, 4313956807710199469514240, 5713284815688746575319040, 5555364891810824965754880, 4018629282561196189286400, 2166468568311906341683200, 862937345197081637683200, 248819241554407312588800, 50064581911193321472000, 6594310609326990950400, 503794534955404492800, 16608611042485862400],
      [-482880748567480579719, -4546918962676586212118, -19496568063858366826800, -50340398138311627251360, -87195615073684754757120, -106807460809593239055360, -94990962560822750822400, -61954570239192186716160, -29546038372664950456320, -10139261952307272744960, -2422842237276939878400, -379613037659317862400, -34700133785193676800, -1384050920207155200],
      [12381557655576425121, 110173507344991406960, 443723479983962176464, 1068296964207785250048, 1710003619968891185664, 1914046627949189775360, 1533246554749831004160, 883606392627863224320, 362586302156357959680, 102969681184161792000, 19128874399668633600, 2076076380310732800, 98860780014796800],
      [-317475837322472439, -2651606095317228494, -9950447444358341448, -22120659124230352752, -32327178322371609600, -32559699250966947840, -23021295397139128320, -11402108492089835520, -3866769493313126400, -852416777679667200, -109502044530278400, -6178798750924800],
      [8140406085191601, 63304612542701288, 219185182652031288, 444495845880645120, 583977782393256960, 518633302729973760, 314798626692587520, 128693767923302400, 33831263615385600, 5148998959104000, 343266597273600],
      [-208728361158759, -1496565805909958, -4723108961122080, -8603337612196800, -9957128348482560, -7583429388810240, -3794911252070400, -1201043014778880, -217662228725760, -17163329863680],
      [5352009260481, 34951066324640, 98996302098144, 158711010329088, 157366968321024, 98704149626880, 38192409722880, 8321614479360, 780151357440],
      [-137231006679, -803683461374, -2001819928248, -2746943417232, -2240799321600, -1085523102720, -288806031360, -32506306560],
      [3518743761, 18107329688, 38570173128, 43501743360, 27378823680, 9108910080, 1250242560],
      [-90224199, -396724598, -693945360, -603260640, -260467200, -44651520],
      [2313441, 8346320, 11242224, 6697728, 1488384],
      [-59319, -164654, -151848, -46512],
      [1521, 2888, 1368],
      [-39, -38],
      [1]
    ]

private def certificate40 : List (List ℤ) :=
    [
      [109951162777600000000000000000000, 1375436766002915642158157167853568, 8024301012488277912412339448315904, 28981619648417852701402994674237440, 72540650255215794136524871445053440, 133464117713588932645311594577920000, 186811137509879959987287970670837760, 203097569025920422678598046135582720, 173567702883702244133964255340032000, 117249478973628991872788101996800000, 62624859629609803227073760868480000, 26323493179785207234668532620928000, 8621985099032207890526411544672000, 2165673621180340414139929732800000, 407317330201386197907482968800000, 55390064484010807509318360000000, 5169567941385045802703239140000, 305249252423928727488599025000, 9925421622851640154311562500, 134329014444608663742562500, 319830986772877770815625],
      [-2748779069440000000000000000000, -33374589007756727425214662311936, -188595589422257749935538803965952, -658258059371730336872327545159680, -1588066696748396656866814451712000, -2807801670479621209414678219161600, -3763746038070390889795082225541120, -3902939461462302640543493309460480, -3166425681131028255015705108480000, -2019167650346151909428494750080000, -1011116948617030656453768555840000, -395126175336756931224829447776000, -119052507394208753731519433280000, -27134715019086364869081302400000, -4547169579438621217452169800000, -537119911018597411734449220000, -41936092777208637136649520000, -1949433830578044588675397500, -44563117490354302733643750, -319830986772877770815625],
      [68719476736000000000000000000, 807750774080334932242491113472, 4408578077257926595626850910208, 14822289019638320765452581273600, 34341598721885377237714977177600, 58107070336705817168183797555200, 74237178510925792568491146301440, 73020601602588701584393552281600, 55871276711096279808577762560000, 33369467545042612446873009600000, 15517906508556789753471767712000, 5571441759676551439381436736000, 1521124842481711203877188048000, 308417312990049772208820120000, 44812042547331181561459020000, 4418744299795441455840000000, 270924259881208004261190000, 8827335234931426474511250, 106610328924292590271875],
      [-1717986918400000000000000000, -19493402217440392953749766144, -102425616533684223787169710080, -330511542381158027438283571200, -732334931978348822882863104000, -1180156248179233455293834711040, -1429023118347429370177497845760, -1324499131046465714984658094080, -948283268122276538915054592000, -525406926283193275083034272000, -224218052830486548836402400000, -72849930883183722860543952000, -17667251091724244702996304000, -3100610472441864404562540000, -375342200465578691845500000, -28998009467407584553950000, -1242771834317467909455000, -21322065784858518054375],
      [42949672960000000000000000, 468904341368431393519730688, 2363226552862562839637213184, 7288194500910833177970032640, 15369516045259104000307875840, 23456708359206707709476352000, 26742091997515530235810129920, 23171640273597938408376330240, 15374677553430336612735264000, 7808606479740706045005600000, 3011865837796586094564240000, 868026664724921503545744000, 181924861962536196419916000, 26552681643130104161700000, 2513111592073944811950000, 135378195459419162250000, 3046009397836931150625],
      [-1073741824000000000000000, -11237589742958720882098176, -54095437010363615749988352, -158672182516120783138836480, -316666688194597442397696000, -454668034172472899838259200, -484168535946922005017879040, -388426530885809395111292160, -236000595053545905623040000, -108208763341325009803440000, -36974090381438044434600000, -9195497082088814404908000, -1600088222939146971030000, -182239878503064256875000, -11999430961175789381250, -338445488648547905625],
      [26843545600000000000000, 268176091172597917949952, 1227025601027152577384448, 3403714308240307145011200, 6385753625708353331635200, 8556989059183798218585600, 8429137615378280595674880, 6186146741176762270310400, 3389455271838618702720000, 1375058731319853620040000, 404892851186055920688000, 83474050530763995102000, 11314335244759940893500, 894632130833224533750, 30767771695322536875],
      [-671088640000000000000, -6368516689805208367104, -27538624541787774105600, -71760660272874560332800, -125551619896984151270400, -155496294745909650973440, -139990895276675025623040, -92553560334866791480320, -44817344311122871488000, -15648173280183071628000, -3814060615110570825000, -611494380203508301500, -57433173831268735500, -2366751668870964375],
      [16777216000000000000, 150373822784347588608, 610410919410192036864, 1482243473338759971840, 2394924539900158506240, 2708454466966824576000, 2194489847665611175680, 1280859017226741912960, 533161203352263486000, 153884800140045975000, 29123990608480267500, 3229919924576845500, 157783444591397625],
      [-419430400000000000, -3526737820640726016, -13331156112402365952, -29872147335431681280, -44035739932216032000, -44778217635604252800, -31997197722610280160, -16035949181394782640, -5510936409058080000, -1233330124168642500, -161202900046938750, -9281379093611625],
      [10485760000000000, 82047188964229632, 285983614464607488, 584197671446188800, 773663024202868800, 693155462843844000, 424846046433528720, 175580997218827200, 46725478274475000, 7211096538896250, 488493636505875],
      [-262144000000000, -1890094025374464, -6001392653493120, -11004380252174400, -12828702371284800, -9848856311133840, -4972471907523120, -1589394450603960, -291275708724000, -23261601738375],
      [6553600000000, 43013253299328, 122497285594944, 197558095775040, 197165162834640, 124557875442000, 48581911418040, 10680109319880, 1011373988625],
      [-163840000000, -963776139456, -2412154678752, -3327431824080, -2729997270000, -1330932002400, -356602976730, -40454959545],
      [4096000000, 21158740512, 45257813328, 51276716400, 32433300900, 10849989150, 1498331835],
      [-102400000, -451714224, -792899640, -691918500, -299999700, -51666615],
      [2560000, 9259848, 12507924, 7474740, 1666665],
      [-64000, -177996, -164502, -50505],
      [1600, 3042, 1443],
      [-40, -39],
      [1]
    ]

private def certificate41 : List (List ℤ) :=
    [
      [180167782956420929503029846064801, 2278031434491929647708179302432000, 13443990390292306858950124213388000, 49164799105651026570023883818672640, 124735688821527253603978314702314880, 232910527761238565841089596289187840, 331334618036446864415025389179699200, 366724261767731130911749572211507200, 319698890864783781222725306243481600, 220830763284707557455752626962432000, 120958452766535938356767838909235200, 52328529459042703137217865318400000, 17720831366096148760391803994112000, 4629247489651258042687244206080000, 912658555558995669276929556480000, 131527511583120721996985401344000, 13219665341281895635054755840000, 862291448597091279332966400000, 32414693999398807928832000000, 561238184347682262220800000, 2551082656125828464640000],
      [-4394336169668803158610484050361, -53904050966799423624711793344040, -307990174420376453005704758549040, -1087918652186213550337671786025920, -2658983474157454330075681029619200, -4768485696393549267053800107786240, -6492415418780702979427978825728000, -6849504816365609166213561670041600, -5664470625571117716046908112896000, -3690585577000031837853340532736000, -1893598574882630377333064151859200, -760871471652110294239820120064000, -236773228021068439063237754880000, -56058389420944201178362675200000, -9833931051213604059988623360000, -1229121724414315752465629184000, -103160899682082012266496000000, -5286321591490740171571200000, -139352890090873379880960000, -1275541328062914232320000],
      [107178930967531784356353269521, 1272228044310209032063016988800, 7017446182069959723981354404720, 23865445418048428579266943641600, 55986616058903265405472877145600, 96029483306730476583182839971840, 124535548950992713170085987123200, 124537386879178266572264964096000, 97059942668499311406720761856000, 59180302302436885395306184704000, 28172948772810423744587051827200, 10390131378731674702530478080000, 2926521364935193789275832320000, 615603172132073369996623872000, 93498972412659760002760704000, 9739459587490784766590976000, 640700423019351622287360000, 22959743905132456181760000, 318885332015728558080000],
      [-2614120267500775228203738281, -29940082913081487767560704040, -158911433280347653751731017600, -518418109141597515548703628800, -1162436374184513632630816780800, -1897790946220194849645054935040, -2331097260840926471749459968000, -2195061613912308346788151296000, -1599533628271171775609153126400, -903978053214294033942891724800, -394544362004569285611592089600, -131539165191594157384138752000, -32871552440382291550666752000, -5977222205730447012397056000, -755220117879500140707840000, -61528924812434825281536000, -2823463877222596608000000, -53147555335954759680000],
      [63759030914653054346432641, 702300555807573476761625600, 3573621950261077341480790400, 11136220540919963750154147840, 23751662902825298943199265280, 36701217204186622047183175680, 42415887748804407252895334400, 37311731738732775692854886400, 25177144122564784303797043200, 13031591055336487419641856000, 5135683751769836303784345600, 1517131060852496384655360000, 327246667355138625110016000, 49418368536548600709120000, 4874073720601517752320000, 276367287746964750336000, 6643444416994344960000],
      [-1555098314991537910888601, -16412733928407998982720040, -79728055702204685949660240, -236171729589731287313325120, -476418912023467732562006400, -692122968368892084038676480, -746627541301298094197760000, -607635577122089965011763200, -375144764695617808539648000, -175135508810506957160448000, -61081074187556345059737600, -15553135636914183340032000, -2781777993569607352320000, -327328042628992204800000, -22421624907355914240000, -664344441699434496000],
      [37929227194915558802161, 381937560015676323862400, 1762552119502945557915920, 4934852951075007063667200, 9352542778391439163555200, 12672309660011807445319680, 12636491431067030028902400, 9400511742674560155648000, 5229258375443169779712000, 2157969904342212280320000, 647892204382270232985600, 136594292066777825280000, 19004749198094499840000, 1550137030632013824000, 55362036808286208000],
      [-925103102315013629321, -8844447074950660992040, -38553057585265417303200, -101341225085870058307200, -178998215923389611548800, -224011830660107737927680, -204004707284958547968000, -136606664396137807872000, -67099404045743471001600, -23808009010624738099200, -5910286007072666419200, -967819575017078784000, -93176285163945984000, -3954431200591872000],
      [22563490300366186081, 203638652895795219200, 832832129060140512800, 2038836241134428567040, 3323569203782395159680, 3795406972228099768320, 3108362004072950169600, 1836019566003526041600, 774515813186071756800, 226940412789522432000, 43695091700151091200, 4943039000739840000, 247151950036992000],
      [-550329031716248441, -4657063887875520040, -17726045981645155440, -40019959594148656320, -59481532653980025600, -61032191203249643520, -44048147171567616000, -22321164637023436800, -7766621304938496000, -1762673976999936000, -234107819340595200, -13730663890944000],
      [13422659310152401, 105645064499216000, 370581987315539120, 762257372879692800, 1017114605335468800, 918855607500472320, 568361342984601600, 237298038276096000, 63874892390400000, 9985937375232000, 686533194547200],
      [-327381934393961, -2373071464704040, -7578520855588800, -13983732059385600, -16414173191404800, -12696840818565120, -6464004083712000, -2085404590080000, -386174921932800, -31206054297600],
      [7984925229121, 52658319372800, 150743370795200, 244484877450240, 245505677518080, 156150294773760, 61361904844800, 13602639052800, 1300252262400],
      [-194754273881, -1150465344040, -2892586154640, -4010050739520, -3307998556800, -1622398095360, -437584896000, -50009702400],
      [4750104241, 24627209600, 52885194320, 60176678400, 38242166400, 12859637760, 1786060800],
      [-115856201, -512640040, -902834400, -790704000, -344188800, -59535360],
      [2825761, 10246400, 13877600, 8317440, 1860480],
      [-68921, -192040, -177840, -54720],
      [1681, 3200, 1520],
      [-41, -40],
      [1]
    ]

/-- Integer tables for k = 0 through 41, certified below by the recurrence. -/
def recordedTable : ℕ → List (List ℤ)
  | 0 => certificate0
  | 1 => certificate1
  | 2 => certificate2
  | 3 => certificate3
  | 4 => certificate4
  | 5 => certificate5
  | 6 => certificate6
  | 7 => certificate7
  | 8 => certificate8
  | 9 => certificate9
  | 10 => certificate10
  | 11 => certificate11
  | 12 => certificate12
  | 13 => certificate13
  | 14 => certificate14
  | 15 => certificate15
  | 16 => certificate16
  | 17 => certificate17
  | 18 => certificate18
  | 19 => certificate19
  | 20 => certificate20
  | 21 => certificate21
  | 22 => certificate22
  | 23 => certificate23
  | 24 => certificate24
  | 25 => certificate25
  | 26 => certificate26
  | 27 => certificate27
  | 28 => certificate28
  | 29 => certificate29
  | 30 => certificate30
  | 31 => certificate31
  | 32 => certificate32
  | 33 => certificate33
  | 34 => certificate34
  | 35 => certificate35
  | 36 => certificate36
  | 37 => certificate37
  | 38 => certificate38
  | 39 => certificate39
  | 40 => certificate40
  | 41 => certificate41
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem recordedTable_verifies (k : Fin 42) :
    verifiesRow (k.val : ℤ) 20 (recordedTable k.val) = true := by
  fin_cases k <;> decide +kernel

def finalRow (k : ℕ) : List ℤ := (recordedTable k).headD []

theorem finalRow_eq (k : ℕ) (hk : k < 42) : finalRow k = cornerTable k 20 := by
  have h := verifiesRow_sound k 20 (recordedTable k) (recordedTable_verifies ⟨k, hk⟩)
  cases hr : recordedTable k with
  | nil => simp [hr] at h
  | cons row rows => simpa [finalRow, hr] using h

def fastValue : ℤ :=
  (-1 : ℤ) ^ (20 + 20 + 1) *
    ∑ b : Bool, ∑ r ∈ Finset.range 21, ∑ s ∈ Finset.range 21,
      let k := bit b + r + s
      let table := finalRow k
      scale k * table[r]?.getD 0 * table[s]?.getD 0

theorem oddValue_eq_fastValue : oddValue 20 = fastValue := by
  unfold oddValue fastValue
  apply congrArg (fun z : ℤ => (-1 : ℤ) ^ (20 + 20 + 1) * z)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun r hr => ?_)
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hk : bit b + r + s < 42 := by
    simp only [Finset.mem_range] at hr hs
    cases b <;> simp <;> omega
  simp only [finalRow_eq _ hk]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem oddValue_twenty : oddValue 20 = -399486605672392107823319245924792520792649 := by
  rw [oddValue_eq_fastValue]
  decide +kernel

theorem a_fortyOne_mod : a 41 % 27 = 24 := by
  change a (20 + 20 + 1) % 27 = 24
  rw [a_odd_formula, oddValue_twenty]
  decide

theorem falseCongruence :
    ¬ ∀ (p h n : ℕ), p.Prime → 1 ≤ h → h < n →
      a n ≡ a (n + 2 * (p - 1) * p ^ (h - 1)) [ZMOD (p : ℤ) ^ h] := by
  intro conjecture
  have h := conjecture 3 3 5 (by decide) (by decide) (by decide)
  change a 5 % 27 = a 41 % 27 at h
  rw [a_five, a_fortyOne_mod] at h
  norm_num at h

end OMA.S_mo_404768



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404768.main) :=
  OMA.S_mo_404768.falseCongruence
