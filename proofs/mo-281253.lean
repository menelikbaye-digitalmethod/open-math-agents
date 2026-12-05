import OMAStatements.S_mo_281253
import Mathlib

namespace OMA.P_mo_281253

open Finset

/-- binary digit sum -/
def s (t : ℕ) : ℕ := (Nat.bitIndices t).length

/-- total size of the first m finite sets in colex order -/
def hh (m : ℕ) : ℕ := ∑ t ∈ range m, s t

lemma s_two_mul (t : ℕ) : s (2 * t) = s t := by simp [s]

lemma s_two_mul_add_one (t : ℕ) : s (2 * t + 1) = s t + 1 := by simp [s]

lemma hh_succ (m : ℕ) : hh (m + 1) = hh m + s m := by simp [hh, sum_range_succ]

lemma hh_two_mul (m : ℕ) : hh (2 * m) = 2 * hh m + m := by
  induction m with
  | zero => simp [hh]
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e, hh_succ, hh_succ, ih, hh_succ, s_two_mul, s_two_mul_add_one]
    ring

lemma hh_two_mul_add_one (m : ℕ) : hh (2 * m + 1) = 2 * hh m + m + s m := by
  rw [hh_succ, hh_two_mul, s_two_mul]

lemma hh_ineq : ∀ n a b : ℕ, a + b ≤ n → b ≤ a → hh a + hh b + b ≤ hh (a + b) := by
  intro n
  induction n with
  | zero =>
    intro a b h1 h2
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [hh]
  | succ n ih =>
    intro a b h1 h2
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp [hh]
    rcases Nat.even_or_odd' a with ⟨x, rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨y, rfl | rfl⟩
    · have e : 2 * x + 2 * y = 2 * (x + y) := by ring
      have := ih x y (by omega) (by omega)
      rw [e, hh_two_mul, hh_two_mul, hh_two_mul]
      omega
    · have e : 2 * x + (2 * y + 1) = 2 * (x + y) + 1 := by ring
      have i1 := ih x y (by omega) (by omega)
      have i2 := ih x (y + 1) (by omega) (by omega)
      have e2 : x + (y + 1) = x + y + 1 := by ring
      rw [e2, hh_succ, hh_succ] at i2
      rw [e, hh_two_mul, hh_two_mul_add_one, hh_two_mul_add_one]
      omega
    · have e : 2 * x + 1 + 2 * y = 2 * (x + y) + 1 := by ring
      have i1 := ih x y (by omega) (by omega)
      have i2 := ih (x + 1) y (by omega) (by omega)
      have e2 : x + 1 + y = x + y + 1 := by ring
      rw [e2, hh_succ, hh_succ] at i2
      rw [e, hh_two_mul, hh_two_mul_add_one, hh_two_mul_add_one]
      omega
    · have e : 2 * x + 1 + (2 * y + 1) = 2 * (x + y + 1) := by ring
      have i2 := ih (x + 1) y (by omega) (by omega)
      have e2 : x + 1 + y = x + y + 1 := by ring
      rw [e2, hh_succ] at i2
      rw [e, hh_two_mul, hh_two_mul_add_one, hh_two_mul_add_one]
      rcases Nat.lt_or_ge y x with hxy | hxy
      · have i3 := ih x (y + 1) (by omega) (by omega)
        have e3 : x + (y + 1) = x + y + 1 := by ring
        rw [e3, hh_succ] at i3
        omega
      · have hxy' : x = y := by omega
        subst hxy'
        omega

lemma sum_split (a : ℕ) (F : Finset (Finset ℕ)) :
    ∑ A ∈ F, A.card = ∑ A ∈ F.nonMemberSubfamily a, A.card
      + ∑ A ∈ F.memberSubfamily a, A.card + (F.memberSubfamily a).card := by
  have h1 : ∑ A ∈ F.memberSubfamily a, A.card + (F.memberSubfamily a).card
      = ∑ A ∈ F.filter (fun A => a ∈ A), A.card := by
    rw [memberSubfamily, sum_image, card_image_of_injOn]
    · rw [card_eq_sum_ones, ← sum_add_distrib]
      refine sum_congr rfl fun A hA => ?_
      have : a ∈ A := (mem_filter.mp hA).2
      rw [card_erase_of_mem this]
      have := card_pos.mpr ⟨a, this⟩
      omega
    · exact (erase_injOn' a).mono (by intro A hA; simpa using (mem_filter.mp hA).2)
    · exact (erase_injOn' a).mono (by intro A hA; simpa using (mem_filter.mp hA).2)
  rw [add_assoc, h1, nonMemberSubfamily, add_comm]
  exact (sum_filter_add_sum_filter_not F (fun A => a ∈ A) _).symm

lemma down_bound : ∀ (U : Finset ℕ) (F : Finset (Finset ℕ)), F ⊆ U.powerset →
    IsLowerSet (F : Set (Finset ℕ)) → ∑ A ∈ F, A.card ≤ hh F.card := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro F hF _
    have : ∑ A ∈ F, A.card = 0 := by
      refine sum_eq_zero fun A hA => ?_
      have := hF hA
      simp at this
      simp [this]
    omega
  | insert a U ha ih =>
    intro F hF hl
    have h0 : F.nonMemberSubfamily a ⊆ U.powerset := by
      intro A hA
      rw [mem_nonMemberSubfamily] at hA
      have := mem_powerset.mp (hF hA.1)
      rw [mem_powerset]
      intro x hx
      rcases mem_insert.mp (this hx) with rfl | h
      · exact absurd hx hA.2
      · exact h
    have hsub : F.memberSubfamily a ⊆ F.nonMemberSubfamily a :=
      hl.memberSubfamily_subset_nonMemberSubfamily
    have i0 := ih _ h0 hl.nonMemberSubfamily
    have i1 := ih _ (hsub.trans h0) hl.memberSubfamily
    have hc := card_memberSubfamily_add_card_nonMemberSubfamily a F
    have hle := card_le_card hsub
    have key := hh_ineq _ _ _ le_rfl hle
    rw [sum_split a F, ← hc, add_comm (F.memberSubfamily a).card]
    omega

lemma s_code (A : Finset ℕ) : s (∑ i ∈ A, 2 ^ i) = A.card := by
  have := Finset.toFinset_bitIndices_sum_two_pow A
  have h2 := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := ∑ i ∈ A, 2 ^ i))
  rw [this] at h2
  exact h2.symm

lemma seg_sum (I : Finset (Finset ℕ))
    (hI : ∀ s ∈ I, ∀ t : Finset ℕ, toColex t < toColex s → t ∈ I) :
    ∑ A ∈ I, A.card = hh I.card := by
  have inj : Function.Injective (fun A : Finset ℕ => ∑ i ∈ A, 2 ^ i) :=
    Finset.geomSum_injective le_rfl
  have hcard : (I.image (fun A : Finset ℕ => ∑ i ∈ A, 2 ^ i)).card = I.card :=
    card_image_of_injective _ inj
  have hlow : ∀ x ∈ I.image (fun A : Finset ℕ => ∑ i ∈ A, 2 ^ i), ∀ y, y < x →
      y ∈ I.image (fun A : Finset ℕ => ∑ i ∈ A, 2 ^ i) := by
    intro x hx y hy
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨y.bitIndices.toFinset, hI A hA _ ?_, ?_⟩
    · rw [← Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (n := 2) le_rfl]
      rw [Finset.sum_toFinset_bitIndices_two_pow]
      exact hy
    · exact Finset.sum_toFinset_bitIndices_two_pow y
  have hsub : I.image (fun A : Finset ℕ => ∑ i ∈ A, 2 ^ i) ⊆ range I.card := by
    intro x hx
    have h1 : range (x + 1) ⊆ I.image (fun A : Finset ℕ => ∑ i ∈ A, 2 ^ i) := by
      intro y hy
      rcases Nat.lt_or_ge y x with h | h
      · exact hlow x hx y h
      · have : y = x := by have := mem_range.mp hy; omega
        rw [this]; exact hx
    have := card_le_card h1
    rw [card_range, hcard] at this
    exact mem_range.mpr (by omega)
  have heq : I.image (fun A : Finset ℕ => ∑ i ∈ A, 2 ^ i) = range I.card :=
    eq_of_subset_of_card_le hsub (by rw [card_range, hcard])
  rw [hh, ← heq, sum_image (fun _ _ _ _ h => inj h)]
  exact sum_congr rfl fun A _ => (s_code A).symm

end OMA.P_mo_281253

theorem OMA.solution : type_of% @OMA.S_mo_281253.main := by
  intro F I hF hI hc
  rw [OMA.P_mo_281253.seg_sum I hI, hc]
  refine OMA.P_mo_281253.down_bound (F.biUnion id) F ?_ hF
  intro A hA
  rw [Finset.mem_powerset]
  exact Finset.subset_biUnion_of_mem id hA
