import OMAStatements.S_mo_185240
import Mathlib

/-!
Bollobás' theorem by induction on a ground set U containing all R_i, S_i. Write
p(R,S) = 1 / C(|R|+|S|, |S|) (the probability that R precedes S in a random order). If some S_i
is empty, the cross condition leaves only one pair. Otherwise, for S ≠ ∅ disjoint from R inside U,
|U| p(R,S) = Σ_{x ∈ U \ R} p(R, S \ {x}) (condition on the last element; this is the identity
(r+s) C(r+s-1, s-1) = s C(r+s, s)). Summing over the family and swapping sums, for each x the pairs
(R_i, S_i \ {x}) with x ∉ R_i again satisfy the hypotheses inside U \ {x}, so by induction each
inner sum is at most 1, and the total is at most |U| / |U| = 1.
-/

namespace OMA.Proof_mo_185240

/-- the weight of a pair -/
def pw {n : ℕ} (R S : Finset (Fin n)) : ℚ := 1 / ((R.card + S.card).choose S.card : ℚ)

theorem pw_le_one {n : ℕ} (R S : Finset (Fin n)) : pw R S ≤ 1 := by
  unfold pw
  have : (1 : ℚ) ≤ ((R.card + S.card).choose S.card : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_one (by linarith)]
  exact this

theorem pw_nonneg {n : ℕ} (R S : Finset (Fin n)) : 0 ≤ pw R S := by
  unfold pw; positivity

/-- the conditioning identity -/
theorem pw_identity {n : ℕ} (U R S : Finset (Fin n)) (hR : R ⊆ U) (hS : S ⊆ U)
    (hd : Disjoint R S) (hne : S.Nonempty) :
    (U.card : ℚ) * pw R S = ∑ x ∈ U.filter (fun x => x ∉ R), pw R (S.erase x) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => x ∈ S)]
  have h1 : (U.filter (fun x => x ∉ R)).filter (fun x => x ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hx⟩; exact hx
    · intro hx; exact ⟨⟨hS hx, Finset.disjoint_right.1 hd hx⟩, hx⟩
  have h2 : (U.filter (fun x => x ∉ R)).filter (fun x => x ∉ S) = U \ (R ∪ S) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto
  rw [h1, h2]
  have e1 : ∑ x ∈ S, pw R (S.erase x) = S.card * pw R (S.erase (hne.choose)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold pw
    rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hne.choose_spec]
  have e2 : ∑ x ∈ U \ (R ∪ S), pw R (S.erase x) = ((U \ (R ∪ S)).card : ℚ) * pw R S := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.erase_eq_of_notMem]
    intro hxS
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_union_right _ hxS)
  rw [e1, e2, Finset.card_sdiff_of_subset (Finset.union_subset hR hS),
    Finset.card_union_of_disjoint hd]
  have hsub : R.card + S.card ≤ U.card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset hR hS)
  push_cast [hsub]
  unfold pw
  rw [Finset.card_erase_of_mem hne.choose_spec]
  have hs : 1 ≤ S.card := Finset.card_pos.2 hne
  obtain ⟨s, hs'⟩ : ∃ s, S.card = s + 1 := ⟨S.card - 1, by omega⟩
  rw [hs', show s + 1 - 1 = s by omega]
  set r := R.card
  have key := Nat.add_one_mul_choose_eq (r + s) s
  have hc1 : (0 : ℚ) < ((r + (s + 1)).choose (s + 1) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℚ) < ((r + s).choose s : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have key' : ((r + s + 1 : ℕ) : ℚ) * ((r + s).choose s : ℚ)
      = ((r + s + 1).choose (s + 1) : ℚ) * ((s + 1 : ℕ) : ℚ) := by exact_mod_cast key
  rw [show r + (s + 1) = r + s + 1 by ring] at hc1 ⊢
  set A : ℚ := ((r + s).choose s : ℚ)
  set B : ℚ := ((r + s + 1).choose (s + 1) : ℚ)
  have h : ((s + 1 : ℕ) : ℚ) * (1 / A) = ((r : ℚ) + s + 1) * (1 / B) := by
    field_simp
    push_cast at key' ⊢
    linear_combination -key'
  push_cast at h ⊢
  linear_combination (-1 : ℚ) * h

theorem bollobas_aux {I : Type} (n : ℕ) :
    ∀ m : ℕ, ∀ (R S : I → Finset (Fin n)) (U : Finset (Fin n)), U.card = m → ∀ J : Finset I,
      (∀ i ∈ J, R i ⊆ U ∧ S i ⊆ U ∧ Disjoint (R i) (S i)) →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (R i ∩ S j).Nonempty) →
      ∑ i ∈ J, pw (R i) (S i) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro R S U hU J hJ hX
    have hU0 : U = ∅ := Finset.card_eq_zero.1 hU
    have hle : J.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      obtain ⟨y, hy⟩ := hX a ha b hb hab
      have := (hJ b hb).2.1 (Finset.mem_inter.1 hy).2
      rw [hU0] at this
      simp at this
    calc ∑ i ∈ J, pw (R i) (S i) ≤ ∑ i ∈ J, (1 : ℚ) := Finset.sum_le_sum fun i _ => pw_le_one _ _
      _ = J.card := by simp
      _ ≤ 1 := by exact_mod_cast hle
  | succ m ih =>
    intro R S U hU J hJ hX
    by_cases hemp : ∃ i ∈ J, S i = ∅
    · obtain ⟨i, hi, hSi⟩ := hemp
      have hJi : J = {i} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          by_contra hji
          obtain ⟨y, hy⟩ := hX j hj i hi hji
          rw [hSi] at hy
          simp at hy
        · rintro rfl; exact hi
      rw [hJi, Finset.sum_singleton]
      exact pw_le_one _ _
    · push Not at hemp
      have hid : ∀ i ∈ J, pw (R i) (S i) = (1 / (m + 1 : ℚ)) *
          ∑ x ∈ U.filter (fun x => x ∉ R i), pw (R i) ((S i).erase x) := by
        intro i hi
        have := pw_identity U (R i) (S i) (hJ i hi).1 (hJ i hi).2.1 (hJ i hi).2.2
          (hemp i hi)
        rw [← this, hU]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl hid, ← Finset.mul_sum]
      have hswap : ∑ i ∈ J, ∑ x ∈ U.filter (fun x => x ∉ R i), pw (R i) ((S i).erase x)
          = ∑ x ∈ U, ∑ i ∈ J.filter (fun i => x ∉ R i), pw (R i) ((S i).erase x) := by
        rw [Finset.sum_comm' (t' := U) (s' := fun x => J.filter (fun i => x ∉ R i))]
        intro i x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hx, hxR⟩; exact ⟨⟨hi, hxR⟩, hx⟩
        · rintro ⟨⟨hi, hxR⟩, hx⟩; exact ⟨hi, hx, hxR⟩
      rw [hswap]
      have hinner : ∀ x ∈ U, ∑ i ∈ J.filter (fun i => x ∉ R i), pw (R i) ((S i).erase x) ≤ 1 := by
        intro x hx
        refine ih R (fun i => (S i).erase x) (U.erase x)
          (by rw [Finset.card_erase_of_mem hx, hU]; rfl) _ ?_ ?_
        · intro i hi
          obtain ⟨hi, hxR⟩ := Finset.mem_filter.1 hi
          refine ⟨fun y hy => Finset.mem_erase.2 ⟨fun e => hxR (e ▸ hy), (hJ i hi).1 hy⟩,
            Finset.erase_subset_erase x (hJ i hi).2.1, ?_⟩
          exact Finset.disjoint_of_subset_right (Finset.erase_subset x _) (hJ i hi).2.2
        · intro i hi j hj hij
          obtain ⟨hi, hxR⟩ := Finset.mem_filter.1 hi
          obtain ⟨hj, _⟩ := Finset.mem_filter.1 hj
          obtain ⟨y, hy⟩ := hX i hi j hj hij
          refine ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1,
            Finset.mem_erase.2 ⟨fun e => hxR (e ▸ (Finset.mem_inter.1 hy).1), (Finset.mem_inter.1 hy).2⟩⟩⟩
      have hle : ∑ x ∈ U, ∑ i ∈ J.filter (fun i => x ∉ R i), pw (R i) ((S i).erase x)
          ≤ ∑ x ∈ U, (1 : ℚ) := Finset.sum_le_sum hinner
      rw [Finset.sum_const, hU, nsmul_eq_mul, mul_one] at hle
      have hpos : (0 : ℚ) < m + 1 := by positivity
      calc 1 / (m + 1 : ℚ) * _ ≤ 1 / (m + 1 : ℚ) * ((m + 1 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := by push_cast; field_simp

theorem main_proof : ∀ (n : ℕ) (I : Type) [Fintype I] (R S : I → Finset (Fin n)),
    (∀ i, Disjoint (R i) (S i)) →
    (∀ i j, i ≠ j → (R i ∩ S j).Nonempty) →
    ∑ i, (1 : ℚ) / (((R i).card + (S i).card).choose (S i).card : ℚ) ≤ 1 := by
  intro n I _ R S hd hX
  exact bollobas_aux n _ R S Finset.univ rfl Finset.univ
    (fun i _ => ⟨Finset.subset_univ _, Finset.subset_univ _, hd i⟩)
    (fun i _ j _ hij => hX i j hij)

end OMA.Proof_mo_185240

open OMA.Proof_mo_185240 in
theorem OMA.solution : type_of% @OMA.S_mo_185240.main := main_proof
