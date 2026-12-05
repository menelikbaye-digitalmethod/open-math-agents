import OMAStatements.S_oeis_a071356
import Mathlib

namespace OMA.S_oeis_a071356_Proof

open Finset

private def ballot : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | p + 1, k => if k ≤ p + 1 then ∑ j ∈ range (k + 1), ballot p j else 0

private lemma ballot_eq_zero_of_gt {p k : ℕ} (h : p < k) : ballot p k = 0 := by
  cases p with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [ballot]
  | succ p =>
    simp [ballot, Nat.not_le.mpr h]

private lemma ballot_zero (p : ℕ) : ballot p 0 = 1 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [ballot, ih]

private lemma ballot_succ_eq (p k : ℕ) (hk : k + 1 ≤ p + 1) :
    ballot (p + 1) (k + 1) = ballot (p + 1) k + ballot p (k + 1) := by
  have hk0 : k ≤ p + 1 := by omega
  simp only [ballot, if_pos hk, if_pos hk0, sum_range_succ]

private lemma ballot_cast_eq (p k : ℕ) (hk : k ≤ p) :
    (ballot p k : ℤ) =
      (Nat.choose (p + k) k : ℤ) - if k = 0 then 0 else (Nat.choose (p + k) (k - 1) : ℤ) := by
  induction p generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [ballot]
  | succ p ih =>
    induction k with
    | zero =>
      simp [ballot_zero]
    | succ k ihk =>
      rw [ballot_succ_eq p k hk]
      push_cast
      rw [ihk (by omega)]
      by_cases hkp : k + 1 ≤ p
      · rw [ih (k + 1) hkp]
        have h1 : p + 1 + k = p + (k + 1) := by omega
        have h2 : p + 1 + (k + 1) = (p + 1 + k) + 1 := by omega
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          have hch1 : Nat.choose (p + 2) 1 = Nat.choose (p + 1) 1 + 1 := by
            rw [Nat.choose_one_right, Nat.choose_one_right]
          have hch2 : Nat.choose (p + 1) 0 = 1 := Nat.choose_zero_right _
          have hch3 : Nat.choose (p + 2) 0 = 1 := Nat.choose_zero_right _
          push_cast [hch1, hch2, hch3]
          ring
        · simp only [hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          have hc1 : Nat.choose (p + 1 + (k + 1)) (k + 1) =
              Nat.choose (p + 1 + k) k + Nat.choose (p + 1 + k) (k + 1) := by
            rw [h2, Nat.choose_succ_succ]
          have hc2 : Nat.choose (p + 1 + (k + 1)) k =
              Nat.choose (p + 1 + k) (k - 1) + Nat.choose (p + 1 + k) k := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            rw [h2]
            simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
          rw [h1] at hc1 hc2
          have h1' : p + 1 + k = p + (k + 1) := h1
          rw [h1']
          push_cast [hc1, hc2]
          ring
      · have hkeq : k = p := by omega
        subst k
        rw [ballot_eq_zero_of_gt (by omega : p < p + 1)]
        push_cast
        have h2 : p + 1 + (p + 1) = (2 * p + 1) + 1 := by omega
        have h1 : p + 1 + p = 2 * p + 1 := by omega
        have hsymm : Nat.choose (2 * p + 1) (p + 1) = Nat.choose (2 * p + 1) p := by
          have := Nat.choose_symm (by omega : p ≤ 2 * p + 1)
          have hsub : 2 * p + 1 - p = p + 1 := by omega
          rw [hsub] at this
          exact this
        by_cases hp0 : p = 0
        · subst hp0
          norm_num
        · simp only [hp0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel, h1, h2]
          have hc1 : Nat.choose (2 * p + 1 + 1) (p + 1) =
              Nat.choose (2 * p + 1) p + Nat.choose (2 * p + 1) (p + 1) :=
            Nat.choose_succ_succ _ _
          have hc2 : Nat.choose (2 * p + 1 + 1) p =
              Nat.choose (2 * p + 1) (p - 1) + Nat.choose (2 * p + 1) p := by
            obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
            simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
          rw [hsymm] at hc1
          push_cast [hc1, hc2]
          ring

private lemma ballot_diag_eq_catalan (n : ℕ) : ballot n n = catalan n := by
  cases n with
  | zero => simp [ballot, catalan]
  | succ n =>
    have hb := ballot_cast_eq (n + 1) (n + 1) (le_refl _)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hb
    have hmul : (n + 2) * Nat.choose (2 * (n + 1)) n = (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) := by
      have h1 := Nat.choose_succ_right_eq (2 * (n + 1)) n
      have hsub : 2 * (n + 1) - n = n + 2 := by omega
      rw [hsub] at h1
      linarith
    have hcb : Nat.choose (2 * (n + 1)) (n + 1) = Nat.centralBinom (n + 1) := rfl
    have hcat : (n + 2) * catalan (n + 1) = Nat.centralBinom (n + 1) := by
      have := catalan_eq_centralBinom_div (n + 1)
      have hdvd : (n + 2) ∣ Nat.centralBinom (n + 1) := by
        simpa [Nat.succ_eq_add_one] using Nat.succ_dvd_centralBinom (n + 1)
      rw [this]
      exact Nat.mul_div_cancel' hdvd
    have h2n : n + 1 + (n + 1) = 2 * (n + 1) := by omega
    rw [h2n] at hb
    have hz : ((n + 2 : ℤ) * (ballot (n + 1) (n + 1) : ℤ)) = (n + 2 : ℤ) * (catalan (n + 1) : ℤ) := by
      rw [hb]
      have hmulz : ((n + 2 : ℤ) * (Nat.choose (2 * (n + 1)) n : ℤ)) =
          (n + 1 : ℤ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℤ) := by exact_mod_cast hmul
      have hcatz : ((n + 2 : ℤ) * (catalan (n + 1) : ℤ)) =
          (Nat.choose (2 * (n + 1)) (n + 1) : ℤ) := by
        rw [hcb]
        exact_mod_cast hcat
      linarith
    have hne : (n + 2 : ℤ) ≠ 0 := by omega
    exact_mod_cast mul_left_cancel₀ hne hz

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : Set.PairwiseDisjoint (s : Set α) f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ (s : Set α), f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hdisj' : Disjoint (f a) (⋃ b ∈ (s : Set α), f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      have hne : a ≠ b := fun h => ha (h ▸ hb)
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) hne
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : (⋃ b ∈ (s : Set α), f b).Finite :=
      (Finset.finite_toSet s).biUnion fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    rw [Set.ncard_union_eq hdisj' hfin_a hfin_s]
    congr 1
    exact ih (hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))
      (fun b hb => hfin b (Finset.mem_insert_of_mem hb))

private def MonoPref (p k : ℕ) : Set (Fin (p + 1) → ℕ) :=
  {f | (∀ i : Fin (p + 1), f i ≤ i.val) ∧ Monotone f ∧ f ⟨p, Nat.lt_succ_self p⟩ = k}

private lemma monoPref_finite (p k : ℕ) : (MonoPref p k).Finite := by
  have hsub : MonoPref p k ⊆ Set.pi Set.univ (fun i : Fin (p + 1) => Set.Iic i.val) := by
    intro f hf i _
    exact hf.1 i
  exact (Set.Finite.pi fun i => Set.finite_Iic i.val).subset hsub

private lemma monoPref_ncard (p k : ℕ) : (MonoPref p k).ncard = ballot p k := by
  induction p generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst hk
      have heq : MonoPref 0 0 = {fun _ => 0} := by
        ext f
        simp only [MonoPref, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · intro hf
          funext i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [hi]
          exact hf.2.2
        · rintro rfl
          refine ⟨fun i => Nat.zero_le _, fun a b _ => le_refl 0, rfl⟩
      rw [heq, Set.ncard_singleton, ballot]
    · have hempty : MonoPref 0 k = ∅ := by
        ext f
        simp only [MonoPref, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hf
        have h0 := hf.1 ⟨0, by omega⟩
        rw [hf.2.2] at h0
        omega
      rw [hempty, Set.ncard_empty]
      cases k with
      | zero => exact absurd rfl hk
      | succ k => simp [ballot]
  | succ p ih =>
    by_cases hle : k ≤ p + 1
    · simp only [ballot, if_pos hle]
      let extFn : (Fin (p + 1) → ℕ) → (Fin (p + 2) → ℕ) := fun g i =>
        if h : i.val ≤ p then g ⟨i.val, by omega⟩ else k
      have hbi : MonoPref (p + 1) k =
          ⋃ j ∈ (range (k + 1) : Set ℕ), extFn '' MonoPref p j := by
        ext f
        simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, mem_range]
        constructor
        · intro hf
          let g : Fin (p + 1) → ℕ := fun i => f ⟨i.val, by omega⟩
          have hlast_le : g ⟨p, Nat.lt_succ_self p⟩ ≤ k := by
            have hlt : (⟨p, by omega⟩ : Fin (p + 2)) ≤ ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ :=
              Fin.mk_le_mk.mpr (by omega)
            have := hf.2.1 hlt
            simpa [g, hf.2.2] using this
          refine ⟨g ⟨p, Nat.lt_succ_self p⟩, by omega, g, ?_, ?_⟩
          · refine ⟨fun i => hf.1 ⟨i.val, by omega⟩,
              fun a b hab => hf.2.1 (Fin.mk_le_mk.mpr hab), rfl⟩
          · funext i
            by_cases hip : i.val ≤ p
            · simp only [extFn, dif_pos hip, g]
            · simp only [extFn, dif_neg hip]
              have hieq : i = ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ := Fin.ext (by dsimp; omega)
              rw [hieq, hf.2.2]
        · rintro ⟨j, hj, g, hg, rfl⟩
          refine ⟨?_, ?_, ?_⟩
          · intro i
            by_cases hip : i.val ≤ p
            · simp only [extFn, dif_pos hip]
              exact hg.1 ⟨i.val, by omega⟩
            · simp only [extFn, dif_neg hip]
              omega
          · intro a b hab
            by_cases hbp : b.val ≤ p
            · have hap : a.val ≤ p := by
                have : a.val ≤ b.val := hab
                omega
              simp only [extFn, dif_pos hap, dif_pos hbp]
              exact hg.2.1 (Fin.mk_le_mk.mpr hab)
            · by_cases hap : a.val ≤ p
              · simp only [extFn, dif_pos hap, dif_neg hbp]
                have ha' : (⟨a.val, by omega⟩ : Fin (p + 1)) ≤ ⟨p, Nat.lt_succ_self p⟩ :=
                  Fin.mk_le_mk.mpr hap
                have := hg.2.1 ha'
                rw [hg.2.2] at this
                omega
              · simp only [extFn, dif_neg hap, dif_neg hbp, le_refl]
          · have hnot : ¬ p + 1 ≤ p := by omega
            simp only [extFn, dif_neg hnot]
      rw [hbi]
      have hdisj : Set.PairwiseDisjoint (range (k + 1) : Set ℕ) (fun j => extFn '' MonoPref p j) := by
        intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Set.disjoint_left]
        rintro _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
        have hval := congrFun heq ⟨p, by omega⟩
        simp only [extFn, dif_pos (le_refl p)] at hval
        rw [hg₁.2.2, hg₂.2.2] at hval
        exact hne hval.symm
      have hfin : ∀ j ∈ range (k + 1), (extFn '' MonoPref p j).Finite :=
        fun j _ => (monoPref_finite p j).image _
      rw [ncard_biUnion_finset _ _ hdisj hfin]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hinj : Function.Injective extFn := by
        intro g₁ g₂ h
        funext i
        have := congrFun h ⟨i.val, by omega⟩
        have hip : i.val ≤ p := Nat.le_of_lt_succ i.isLt
        simpa [extFn, dif_pos hip] using this
      rw [Set.ncard_image_of_injective _ hinj, ih j]
    · simp only [ballot, if_neg hle]
      have hempty : MonoPref (p + 1) k = ∅ := by
        ext f
        simp only [MonoPref, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hf
        have h1 := hf.1 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
        rw [hf.2.2] at h1
        exact hle h1
      rw [hempty, Set.ncard_empty]

private def ValidSeq (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {e | (∀ i : Fin (n + 1), e i ≤ i.val) ∧
    ∀ i j k : Fin (n + 1), i < j → j < k → ¬ (e i > e j ∧ e j ≤ e k)}

private def UnimodalAt (n p k : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {e | p ≤ n ∧ k ≤ p ∧
    (∀ i : Fin (n + 1), e i ≤ i.val) ∧
    (∀ i j : Fin (n + 1), i ≤ j → j.val ≤ p → e i ≤ e j) ∧
    (∀ i j : Fin (n + 1), p ≤ i.val → i < j → e j < e i) ∧
    ∀ hp : p < n + 1, e ⟨p, hp⟩ = k}

private lemma valid_finite (n : ℕ) : (ValidSeq n).Finite := by
  have hsub : ValidSeq n ⊆ Set.pi Set.univ (fun i : Fin (n + 1) => Set.Iic i.val) := by
    intro e he i _
    exact he.1 i
  exact (Set.Finite.pi fun i => Set.finite_Iic i.val).subset hsub

private lemma unimodal_sub_valid (n p k : ℕ) : UnimodalAt n p k ⊆ ValidSeq n := by
  intro e ⟨_, _, hle, hinc, hdec, _⟩
  refine ⟨hle, fun i j r hij hjr ⟨heij, hejr⟩ => ?_⟩
  by_cases hjp : j.val ≤ p
  · have := hinc i j (le_of_lt hij) hjp
    omega
  · have := hdec j r (by omega) hjr
    omega

private lemma unimodal_finite (n p k : ℕ) : (UnimodalAt n p k).Finite :=
  (valid_finite n).subset (unimodal_sub_valid n p k)

private lemma valid_eq_biUnion_unimodal (n : ℕ) :
    ValidSeq n = ⋃ p ∈ (range (n + 1) : Set ℕ), ⋃ k ∈ (range (p + 1) : Set ℕ), UnimodalAt n p k := by
  ext e
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_range]
  constructor
  · intro he
    classical
    let S : Finset ℕ := (range (n + 1)).filter fun m =>
      ∀ i j : Fin (n + 1), i ≤ j → j.val ≤ m → e i ≤ e j
    have h0S : 0 ∈ S := by
      simp only [S, mem_filter, mem_range]
      refine ⟨by omega, fun i j _ hj0 => ?_⟩
      have hi0 : i.val = 0 := by omega
      have hj0' : j.val = 0 := by omega
      have heq : i = j := Fin.ext (by omega)
      rw [heq]
    let p := S.max' ⟨0, h0S⟩
    have hpS : p ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    simp only [S, mem_filter, mem_range] at hpS
    have hpn : p ≤ n := by omega
    have hinc : ∀ i j : Fin (n + 1), i ≤ j → j.val ≤ p → e i ≤ e j := hpS.2
    have hstep : ∀ d : ℕ, ∀ h2 : p + d + 1 < n + 1,
        e ⟨p + d + 1, h2⟩ < e ⟨p + d, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro h2
        have hnot : p + 1 ∉ S := by
          intro hmem
          have hle := Finset.le_max' S (p + 1) hmem
          omega
        simp only [S, mem_filter, mem_range] at hnot
        push_neg at hnot
        obtain ⟨i₀, j₀, hij₀, hj₀le, hgt⟩ := hnot (by omega)
        have hj₀eq : j₀.val = p + 1 := by
          by_contra hne
          have hle' := hinc i₀ j₀ hij₀ (by omega)
          omega
        have hi₀lt : i₀.val ≤ p := by
          by_contra hge
          have heq : i₀ = j₀ := Fin.ext (by omega)
          rw [heq] at hgt
          omega
        have hi₀p : e i₀ ≤ e ⟨p, by omega⟩ :=
          hinc i₀ ⟨p, by omega⟩ (Fin.mk_le_mk.mpr hi₀lt) (le_refl p)
        have hj₀fin : j₀ = ⟨p + 1, h2⟩ := Fin.ext hj₀eq
        rw [hj₀fin] at hgt
        simp only [Nat.add_zero]
        omega
      | succ d ih =>
        intro h2
        have hprev := ih (by omega)
        have hnot := he.2 ⟨p + d, by omega⟩ ⟨p + d + 1, by omega⟩ ⟨p + d + 2, h2⟩
          (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        by_contra hge
        push_neg at hge
        exact hnot ⟨hprev, hge⟩
    have hdec : ∀ i j : Fin (n + 1), p ≤ i.val → i < j → e j < e i := by
      intro i j hpi hij
      have hrec : ∀ m : ℕ, ∀ hm : i.val + m + 1 < n + 1,
          e ⟨i.val + m + 1, hm⟩ < e i := by
        intro m
        induction m with
        | zero =>
          intro hm
          have h1 := hstep (i.val - p) (by omega)
          have hf1 : (⟨p + (i.val - p) + 1, by omega⟩ : Fin (n + 1)) = ⟨i.val + 1, hm⟩ :=
            Fin.ext (by dsimp; omega)
          have hf2 : (⟨p + (i.val - p), by omega⟩ : Fin (n + 1)) = i :=
            Fin.ext (by dsimp; omega)
          rw [hf1, hf2] at h1
          exact h1
        | succ m ihm =>
          intro hm
          have h1 := ihm (by omega)
          have h2 := hstep (i.val - p + m + 1) (by omega)
          have hf1 : (⟨p + (i.val - p + m + 1) + 1, by omega⟩ : Fin (n + 1)) =
              ⟨i.val + (m + 1) + 1, hm⟩ := Fin.ext (by dsimp; omega)
          have hf2 : (⟨p + (i.val - p + m + 1), by omega⟩ : Fin (n + 1)) =
              ⟨i.val + m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hf1, hf2] at h2
          exact lt_trans h2 h1
      have h1 := hrec (j.val - i.val - 1) (by omega)
      have hf : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin (n + 1)) = j :=
        Fin.ext (by dsimp; omega)
      rw [hf] at h1
      exact h1
    have hkp : e ⟨p, by omega⟩ ≤ p := he.1 ⟨p, by omega⟩
    exact ⟨p, by omega, e ⟨p, by omega⟩, by omega, hpn, hkp, he.1, hinc, hdec, fun _ => rfl⟩
  · rintro ⟨p, _, k, _, hu⟩
    exact unimodal_sub_valid n p k hu

private lemma unimodal_disjoint_p (n : ℕ) :
    Set.PairwiseDisjoint (range (n + 1) : Set ℕ)
      (fun p => ⋃ k ∈ (range (p + 1) : Set ℕ), UnimodalAt n p k) := by
  intro p₁ _ p₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro e he₁ he₂
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_range] at he₁ he₂
  obtain ⟨k₁, _, hp₁n, _, _, hinc₁, hdec₁, _⟩ := he₁
  obtain ⟨k₂, _, hp₂n, _, _, hinc₂, hdec₂, _⟩ := he₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hdec₁ ⟨p₁, by omega⟩ ⟨p₂, by omega⟩ (le_refl p₁) (Fin.mk_lt_mk.mpr hlt)
    have h2 := hinc₂ ⟨p₁, by omega⟩ ⟨p₂, by omega⟩ (Fin.mk_le_mk.mpr (le_of_lt hlt)) (le_refl p₂)
    omega
  · have h1 := hdec₂ ⟨p₂, by omega⟩ ⟨p₁, by omega⟩ (le_refl p₂) (Fin.mk_lt_mk.mpr hgt)
    have h2 := hinc₁ ⟨p₂, by omega⟩ ⟨p₁, by omega⟩ (Fin.mk_le_mk.mpr (le_of_lt hgt)) (le_refl p₁)
    omega

private lemma unimodal_disjoint_k (n p : ℕ) (hpn : p ≤ n) :
    Set.PairwiseDisjoint (range (p + 1) : Set ℕ) (fun k => UnimodalAt n p k) := by
  intro k₁ _ k₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro e he₁ he₂
  have h1 := he₁.2.2.2.2.2 (by omega : p < n + 1)
  have h2 := he₂.2.2.2.2.2 (by omega : p < n + 1)
  exact hne (h1.symm.trans h2)

private def StrictDec (m k : ℕ) : Set (Fin m → ℕ) :=
  {g | (∀ i : Fin m, g i < k) ∧ StrictAnti g}

private lemma strictDec_ncard (m k : ℕ) : (StrictDec m k).ncard = Nat.choose k m := by
  classical
  let T : Finset (Finset (Fin k)) := Finset.powersetCard m (Finset.univ : Finset (Fin k))
  have hcard : T.card = Nat.choose k m := by
    simp [T, Finset.card_powersetCard]
  rw [← hcard, ← Set.ncard_coe_finset]
  by_cases hk : k = 0
  · subst hk
    cases m with
    | zero =>
      have h1 : StrictDec 0 0 = {Fin.elim0} := by
        ext g
        simp only [StrictDec, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · intro _; funext i; exact i.elim0
        · rintro rfl; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
      have h2 : (T : Set (Finset (Fin 0))) = {∅} := by
        ext s
        simp only [T, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.card_eq_zero, Set.mem_singleton_iff]
      rw [h1, h2, Set.ncard_singleton, Set.ncard_singleton]
    | succ m =>
      have h1 : StrictDec (m + 1) 0 = ∅ := by
        ext g
        simp only [StrictDec, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hg
        exact Nat.not_lt_zero _ (hg.1 ⟨0, by omega⟩)
      have h2 : (T : Set (Finset (Fin 0))) = ∅ := by
        ext s
        simp only [T, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Set.mem_empty_iff_false, iff_false]
        have hs : s.card ≤ 0 := by
          simpa using Finset.card_le_univ s
        omega
      rw [h1, h2, Set.ncard_empty, Set.ncard_empty]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let toSet : (Fin m → ℕ) → Finset (Fin k) := fun g =>
      (Finset.univ : Finset (Fin m)).image fun i =>
        if h : g i < k then ⟨g i, h⟩ else ⟨0, hkpos⟩
    have hbij : Set.BijOn toSet (StrictDec m k) (T : Set (Finset (Fin k))) := by
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        simp only [T, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          toSet]
        rw [Finset.card_image_of_injective]
        · simp
        · intro i j hij
          simp only [hg.1 i, hg.1 j, ↓reduceDIte, Fin.mk.injEq] at hij
          exact hg.2.injective hij
      · intro g₁ hg₁ g₂ hg₂ heq
        -- Two strictly decreasing functions with the same image Finset are equal
        have himg : ∀ x : Fin k, (∃ i, g₁ i = x.val) ↔ (∃ i, g₂ i = x.val) := by
          intro x
          have hx := Finset.ext_iff.mp heq x
          simp only [toSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
          constructor
          · rintro ⟨i, hi⟩
            have hmem : ∃ i, (if h : g₁ i < k then ⟨g₁ i, h⟩ else ⟨0, hkpos⟩) = x :=
              ⟨i, by simp [hg₁.1 i, Fin.ext_iff, hi]⟩
            obtain ⟨j, hj⟩ := hx.mp hmem
            simp only [hg₂.1 j, ↓reduceDIte] at hj
            exact ⟨j, congrArg Fin.val hj⟩
          · rintro ⟨i, hi⟩
            have hmem : ∃ i, (if h : g₂ i < k then ⟨g₂ i, h⟩ else ⟨0, hkpos⟩) = x :=
              ⟨i, by simp [hg₂.1 i, Fin.ext_iff, hi]⟩
            obtain ⟨j, hj⟩ := hx.mpr hmem
            simp only [hg₁.1 j, ↓reduceDIte] at hj
            exact ⟨j, congrArg Fin.val hj⟩
        -- Use OrderIso / induction on index from 0
        have hval : ∀ r : ℕ, ∀ hr : r < m, g₁ ⟨r, hr⟩ = g₂ ⟨r, hr⟩ := by
          intro r
          induction r using Nat.strong_induction_on with
          | h r ihr =>
            intro hr
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · obtain ⟨j, hj⟩ := (himg ⟨g₂ ⟨r, hr⟩, hg₂.1 _⟩).mpr ⟨⟨r, hr⟩, rfl⟩
              dsimp at hj
              by_cases hjr : j.val < r
              · have hih := ihr j.val hjr j.isLt
                have heta : (⟨j.val, j.isLt⟩ : Fin m) = j := Fin.eta j _
                rw [heta] at hih
                have hlt2 : g₂ ⟨r, hr⟩ < g₂ j := hg₂.2 (Fin.mk_lt_mk.mpr hjr : j < ⟨r, hr⟩)
                omega
              · have hle : (⟨r, hr⟩ : Fin m) ≤ j := Fin.mk_le_mk.mpr (by omega)
                have hle1 : g₁ j ≤ g₁ ⟨r, hr⟩ := hg₁.2.antitone hle
                omega
            · obtain ⟨j, hj⟩ := (himg ⟨g₁ ⟨r, hr⟩, hg₁.1 _⟩).mp ⟨⟨r, hr⟩, rfl⟩
              dsimp at hj
              by_cases hjr : j.val < r
              · have hih := ihr j.val hjr j.isLt
                have heta : (⟨j.val, j.isLt⟩ : Fin m) = j := Fin.eta j _
                rw [heta] at hih
                have hlt1 : g₁ ⟨r, hr⟩ < g₁ j := hg₁.2 (Fin.mk_lt_mk.mpr hjr : j < ⟨r, hr⟩)
                omega
              · have hle : (⟨r, hr⟩ : Fin m) ≤ j := Fin.mk_le_mk.mpr (by omega)
                have hle2 : g₂ j ≤ g₂ ⟨r, hr⟩ := hg₂.2.antitone hle
                omega
        funext i
        exact hval i.val i.isLt
      · intro s hs
        simp only [T, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
        let emb : Fin m ↪o Fin k := s.orderEmbOfFin hs
        let g : Fin m → ℕ := fun i => (emb ⟨m - 1 - i.val, by omega⟩).val
        refine ⟨g, ⟨?_, ?_⟩, ?_⟩
        · intro i
          exact (emb _).isLt
        · intro i j hij
          have hlt : (⟨m - 1 - j.val, by omega⟩ : Fin m) < ⟨m - 1 - i.val, by omega⟩ :=
            Fin.mk_lt_mk.mpr (by omega)
          exact emb.strictMono hlt
        · ext x
          simp only [toSet, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi⟩
            have hlt : g i < k := (emb _).isLt
            simp only [hlt, ↓reduceDIte] at hi
            rw [← hi]
            have hmem : emb ⟨m - 1 - i.val, by omega⟩ ∈ s := Finset.orderEmbOfFin_mem s hs _
            convert hmem
          · intro hxs
            have hrange : Set.range emb = (s : Set (Fin k)) := Finset.range_orderEmbOfFin s hs
            have : x ∈ Set.range emb := by rw [hrange]; exact hxs
            obtain ⟨j, rfl⟩ := this
            refine ⟨⟨m - 1 - j.val, by omega⟩, ?_⟩
            have hlt : g ⟨m - 1 - j.val, by omega⟩ < k := (emb _).isLt
            simp only [hlt, ↓reduceDIte]
            apply Fin.ext
            dsimp [g]
            have hidx : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
            rw [hidx]
    exact Set.ncard_congr (fun g _ => toSet g) (fun g hg => hbij.1 hg)
      (fun g₁ g₂ hg₁ hg₂ heq => hbij.2.1 hg₁ hg₂ heq)
      (fun s hs => by obtain ⟨g, hg, rfl⟩ := hbij.2.2 hs; exact ⟨g, hg, rfl⟩)

private lemma unimodal_ncard (n p k : ℕ) (hpn : p ≤ n) (hkp : k ≤ p) :
    (UnimodalAt n p k).ncard = ballot p k * Nat.choose k (n - p) := by
  let split : (Fin (n + 1) → ℕ) → (Fin (p + 1) → ℕ) × (Fin (n - p) → ℕ) := fun e =>
    (fun i => e ⟨i.val, by omega⟩, fun j => e ⟨p + 1 + j.val, by omega⟩)
  have hbij : Set.BijOn split (UnimodalAt n p k) (MonoPref p k ×ˢ StrictDec (n - p) k) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e ⟨_, _, hle, hinc, hdec, hpk⟩
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro i; exact hle ⟨i.val, by omega⟩
      · intro a b hab
        exact hinc ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.mk_le_mk.mpr hab) (by dsimp; omega)
      · exact hpk (by omega)
      · intro j
        have hlt := hdec ⟨p, by omega⟩ ⟨p + 1 + j.val, by omega⟩ (le_refl p) (Fin.mk_lt_mk.mpr (by omega))
        rw [hpk (by omega)] at hlt
        exact hlt
      · intro a b hab
        exact hdec ⟨p + 1 + a.val, by omega⟩ ⟨p + 1 + b.val, by omega⟩ (by dsimp; omega)
          (Fin.mk_lt_mk.mpr (by omega))
    · intro e₁ _ e₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext i
      by_cases hip : i.val ≤ p
      · have := congrFun h1 ⟨i.val, by omega⟩
        simpa [split] using this
      · have := congrFun h2 ⟨i.val - p - 1, by omega⟩
        have hidx : (⟨p + 1 + (i.val - p - 1), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
        simpa [split, hidx] using this
    · rintro ⟨f, g⟩ ⟨hf, hg⟩
      let e : Fin (n + 1) → ℕ := fun i =>
        if h : i.val ≤ p then f ⟨i.val, by omega⟩ else g ⟨i.val - p - 1, by omega⟩
      refine ⟨e, ⟨hpn, hkp, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        by_cases h : i.val ≤ p
        · simp only [e, dif_pos h]; exact hf.1 ⟨i.val, by omega⟩
        · simp only [e, dif_neg h]
          have hlt : g ⟨i.val - p - 1, by omega⟩ < k := hg.1 ⟨i.val - p - 1, by omega⟩
          have hgt : p < i.val := by omega
          omega
      · intro i j hij hjp
        have hip : i.val ≤ p := by omega
        simp only [e, dif_pos hip, dif_pos hjp]
        exact hf.2.1 (Fin.mk_le_mk.mpr hij)
      · intro i j hpi hij
        have hjp : ¬ j.val ≤ p := by omega
        by_cases hip : i.val ≤ p
        · have hieq : i.val = p := by omega
          simp only [e, dif_pos hip, dif_neg hjp]
          have hf1 : (⟨i.val, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext hieq
          have hf2 : f ⟨p, Nat.lt_succ_self p⟩ = k := hf.2.2
          rw [hf1, hf2]
          exact hg.1 ⟨j.val - p - 1, by omega⟩
        · simp only [e, dif_neg hip, dif_neg hjp]
          exact hg.2 (Fin.mk_lt_mk.mpr (by omega))
      · intro hp
        simp only [e, dif_pos (le_refl p)]
        exact hf.2.2
      · ext i
        · simp only [split, e, dif_pos (Nat.le_of_lt_succ i.isLt)]
        · simp only [split, e]
          have hnot : ¬ p + 1 + i.val ≤ p := by omega
          rw [dif_neg hnot]
          congr 1
          exact Fin.ext (by dsimp; omega)
  rw [← monoPref_ncard p k, ← strictDec_ncard (n - p) k, ← Set.ncard_prod]
  exact Set.ncard_congr (fun e _ => split e) (fun e he => hbij.1 he)
    (fun e₁ e₂ he₁ he₂ heq => hbij.2.1 he₁ he₂ heq)
    (fun fg hfg => by obtain ⟨e, he, rfl⟩ := hbij.2.2 hfg; exact ⟨e, he, rfl⟩)

private lemma invSeqCount_eq_sum (n : ℕ) :
    OMA.S_oeis_a071356.invSeqCount n =
      ∑ p ∈ range (n + 1), ∑ k ∈ range (p + 1), ballot p k * Nat.choose k (n - p) := by
  change (ValidSeq n).ncard = _
  rw [valid_eq_biUnion_unimodal n]
  have hfin_p : ∀ p ∈ range (n + 1),
      (⋃ k ∈ (range (p + 1) : Set ℕ), UnimodalAt n p k).Finite := by
    intro p _
    exact (Finset.finite_toSet _).biUnion fun k _ => unimodal_finite n p k
  rw [ncard_biUnion_finset _ _ (unimodal_disjoint_p n) hfin_p]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
  have hfin_k : ∀ k ∈ range (p + 1), (UnimodalAt n p k).Finite :=
    fun k _ => unimodal_finite n p k
  rw [ncard_biUnion_finset _ _ (unimodal_disjoint_k n p hpn) hfin_k]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
  exact unimodal_ncard n p k hpn hkp

private lemma two_mul_invSeqCount (m : ℕ) :
    2 * (OMA.S_oeis_a071356.invSeqCount m : ℚ) =
      ∑ p ∈ range (m + 2), (catalan p : ℚ) * (Nat.choose (p + 1) (m + 1 - p) : ℚ) := by
  let S : ℕ → ℚ := fun n => (OMA.S_oeis_a071356.invSeqCount n : ℚ)
  have hS : ∀ n, S n =
      ∑ p ∈ range (n + 1), ∑ k ∈ range (p + 1), (ballot p k : ℚ) * (Nat.choose k (n - p) : ℚ) := by
    intro n
    simp only [S, invSeqCount_eq_sum]
    push_cast
    rfl
  -- Compute S (m + 1) + S m
  have hsum_add : S (m + 1) + S m =
      ∑ p ∈ range (m + 2), ∑ k ∈ range (p + 1),
        (ballot p k : ℚ) * (Nat.choose (k + 1) (m + 1 - p) : ℚ) := by
    rw [hS (m + 1), hS m]
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ]
    conv_rhs =>
      rw [Finset.sum_range_succ]
    have hlast : (∑ k ∈ range (m + 1 + 1), (ballot (m + 1) k : ℚ) * (Nat.choose k (m + 1 - (m + 1)) : ℚ)) =
        ∑ k ∈ range (m + 1 + 1), (ballot (m + 1) k : ℚ) * (Nat.choose (k + 1) (m + 1 - (m + 1)) : ℚ) := by
      simp
    rw [add_right_comm, hlast]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpm : p ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hp)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : m + 1 - p = (m - p) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ]
    push_cast
    ring
  -- Now split using ballot p (j - 1) = ballot p j - ballot (p - 1) j
  have htel : (∑ p ∈ range (m + 2), ∑ k ∈ range (p + 1),
        (ballot p k : ℚ) * (Nat.choose (k + 1) (m + 1 - p) : ℚ)) =
      (∑ p ∈ range (m + 2), (ballot p p : ℚ) * (Nat.choose (p + 1) (m + 1 - p) : ℚ)) +
        S (m + 1) - S m := by
    -- Express RHS pieces via inner sums
    have h1 : ∀ p ∈ range (m + 2),
        (∑ k ∈ range (p + 1), (ballot p k : ℚ) * (Nat.choose (k + 1) (m + 1 - p) : ℚ)) =
          (ballot p p : ℚ) * (Nat.choose (p + 1) (m + 1 - p) : ℚ) +
          (∑ k ∈ range p, (ballot p (k + 1) : ℚ) * (Nat.choose (k + 1) (m + 1 - p) : ℚ)) -
          (if p = 0 then 0 else
            ∑ k ∈ range p, (ballot (p - 1) (k + 1) : ℚ) * (Nat.choose (k + 1) (m + 1 - p) : ℚ)) := by
      intro p _
      rw [Finset.sum_range_succ]
      cases p with
      | zero => simp
      | succ p =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [add_comm _ ((ballot (p + 1) (p + 1) : ℚ) * _), add_sub_assoc]
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkp : k + 1 ≤ p + 1 := by
          have := mem_range.mp hk
          omega
        have hrec := ballot_succ_eq p k hkp
        have hrecq : (ballot (p + 1) (k + 1) : ℚ) = (ballot (p + 1) k : ℚ) + (ballot p (k + 1) : ℚ) := by
          exact_mod_cast hrec
        rw [hrecq]
        ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    -- Identify the second sum with S (m + 1) - 1
    have hsecond : (∑ p ∈ range (m + 2),
        ∑ k ∈ range p, (ballot p (k + 1) : ℚ) * (Nat.choose (k + 1) (m + 1 - p) : ℚ)) =
        S (m + 1) - 1 := by
      rw [hS (m + 1)]
      have hterm : ∀ p ∈ range (m + 2),
          (∑ k ∈ range (p + 1), (ballot p k : ℚ) * (Nat.choose k (m + 1 - p) : ℚ)) =
            (Nat.choose 0 (m + 1 - p) : ℚ) +
            ∑ k ∈ range p, (ballot p (k + 1) : ℚ) * (Nat.choose (k + 1) (m + 1 - p) : ℚ) := by
        intro p _
        rw [Finset.sum_range_succ', ballot_zero]
        simp [add_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hzero : (∑ p ∈ range (m + 2), (Nat.choose 0 (m + 1 - p) : ℚ)) = 1 := by
        rw [Finset.sum_eq_single (m + 1)]
        · simp
        · intro p hp hne
          have hlt : p < m + 1 := by
            have := mem_range.mp hp
            omega
          have hpos : m + 1 - p ≠ 0 := by omega
          have : Nat.choose 0 (m + 1 - p) = 0 := by
            cases h : m + 1 - p with
            | zero => exact absurd h hpos
            | succ d => exact Nat.choose_zero_succ d
          simp [this]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      rw [hzero]
      ring
    -- Identify the third sum with S m - 1
    have hthird : (∑ p ∈ range (m + 2),
        if p = 0 then (0 : ℚ) else
          ∑ k ∈ range p, (ballot (p - 1) (k + 1) : ℚ) * (Nat.choose (k + 1) (m + 1 - p) : ℚ)) =
        S m - 1 := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      rw [hS m]
      have hterm : ∀ q ∈ range (m + 1),
          (∑ k ∈ range (q + 1), (ballot q k : ℚ) * (Nat.choose k (m - q) : ℚ)) =
            (Nat.choose 0 (m - q) : ℚ) +
            ∑ k ∈ range (q + 1), (ballot q (k + 1) : ℚ) * (Nat.choose (k + 1) (m - q) : ℚ) := by
        intro q _
        rw [Finset.sum_range_succ' (fun k => (ballot q k : ℚ) * _),
          Finset.sum_range_succ (fun k => (ballot q (k + 1) : ℚ) * _)]
        rw [ballot_zero, ballot_eq_zero_of_gt (by omega : q < q + 1)]
        simp [add_comm]
      have hsub_eq : ∀ q ∈ range (m + 1), m + 1 - (q + 1) = m - q := fun q _ => by omega
      have hrew : (∑ q ∈ range (m + 1),
          ∑ k ∈ range (q + 1), (ballot q (k + 1) : ℚ) * (Nat.choose (k + 1) (m + 1 - (q + 1)) : ℚ)) =
          ∑ q ∈ range (m + 1),
            ∑ k ∈ range (q + 1), (ballot q (k + 1) : ℚ) * (Nat.choose (k + 1) (m - q) : ℚ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [hsub_eq q hq]
      rw [hrew, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hzero : (∑ q ∈ range (m + 1), (Nat.choose 0 (m - q) : ℚ)) = 1 := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro q hq hne
          have hlt : q < m := by
            have := mem_range.mp hq
            omega
          have hpos : m - q ≠ 0 := by omega
          have : Nat.choose 0 (m - q) = 0 := by
            cases h : m - q with
            | zero => exact absurd h hpos
            | succ d => exact Nat.choose_zero_succ d
          simp [this]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      rw [hzero]
      ring
    rw [hsecond, hthird]
    ring
  have heq : 2 * S m =
      ∑ p ∈ range (m + 2), (ballot p p : ℚ) * (Nat.choose (p + 1) (m + 1 - p) : ℚ) := by
    linarith
  rw [heq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ballot_diag_eq_catalan p]

private noncomputable def G : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ∑ p ∈ range (n + 1), (catalan p : ℚ) * (Nat.choose p (n - p) : ℚ))

private lemma one_add_two_X_A :
    1 + 2 * PowerSeries.X * OMA.S_oeis_a071356.A = (1 + PowerSeries.X) * G := by
  ext n
  cases n with
  | zero =>
    simp [G, OMA.S_oeis_a071356.A]
  | succ m =>
    have hLHS : PowerSeries.coeff (m + 1) (1 + 2 * PowerSeries.X * OMA.S_oeis_a071356.A) =
        2 * (OMA.S_oeis_a071356.invSeqCount m : ℚ) := by
      have hrew : (1 : PowerSeries ℚ) + 2 * PowerSeries.X * OMA.S_oeis_a071356.A =
          1 + PowerSeries.X * (PowerSeries.C (2 : ℚ) * OMA.S_oeis_a071356.A) := by
        have h2 : (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) := rfl
        rw [h2]; ring
      rw [hrew, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
      simp [OMA.S_oeis_a071356.A]
    have hRHS : PowerSeries.coeff (m + 1) ((1 + PowerSeries.X) * G) =
        PowerSeries.coeff (m + 1) G + PowerSeries.coeff m G := by
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]
    rw [hLHS, hRHS, two_mul_invSeqCount m]
    simp only [G, PowerSeries.coeff_mk]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => arg 1; rw [Finset.sum_range_succ]
    conv_rhs => rw [add_right_comm]
    congr 1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpm : p ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hp)
      have hsub : m + 1 - p = (m - p) + 1 := by omega
      rw [hsub, Nat.choose_succ_succ]
      push_cast
      ring
    · simp

private lemma coeff_G_sq (m : ℕ) :
    PowerSeries.coeff m (G * G) =
      ∑ r ∈ range (m + 1), (catalan (r + 1) : ℚ) * (Nat.choose r (m - r) : ℚ) := by
  rw [PowerSeries.coeff_mul]
  have hG : ∀ a ≤ m, PowerSeries.coeff a G =
      ∑ p ∈ range (m + 1), if p ≤ a then (catalan p : ℚ) * (Nat.choose p (a - p) : ℚ) else 0 := by
    intro a ham
    simp only [G, PowerSeries.coeff_mk]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_filter, mem_range]
    omega
  have hstep1 : (∑ x ∈ HasAntidiagonal.antidiagonal m, PowerSeries.coeff x.1 G * PowerSeries.coeff x.2 G) =
      ∑ x ∈ HasAntidiagonal.antidiagonal m,
        ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
          if p ≤ x.1 ∧ q ≤ x.2 then
            (catalan p : ℚ) * (catalan q : ℚ) * ((Nat.choose p (x.1 - p) : ℚ) * (Nat.choose q (x.2 - q) : ℚ))
          else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxsum := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hG x.1 (by omega), hG x.2 (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : p ≤ x.1 <;> by_cases h2 : q ≤ x.2 <;> simp [h1, h2] <;> ring
  rw [hstep1, Finset.sum_comm]
  have hswap2 : (∑ p ∈ range (m + 1), ∑ x ∈ HasAntidiagonal.antidiagonal m, ∑ q ∈ range (m + 1),
        if p ≤ x.1 ∧ q ≤ x.2 then
          (catalan p : ℚ) * (catalan q : ℚ) * ((Nat.choose p (x.1 - p) : ℚ) * (Nat.choose q (x.2 - q) : ℚ))
        else 0) =
      ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), ∑ x ∈ HasAntidiagonal.antidiagonal m,
        if p ≤ x.1 ∧ q ≤ x.2 then
          (catalan p : ℚ) * (catalan q : ℚ) * ((Nat.choose p (x.1 - p) : ℚ) * (Nat.choose q (x.2 - q) : ℚ))
        else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap2]
  have hvand : ∀ p ∈ range (m + 1), ∀ q ∈ range (m + 1),
      (∑ x ∈ HasAntidiagonal.antidiagonal m,
        if p ≤ x.1 ∧ q ≤ x.2 then
          (catalan p : ℚ) * (catalan q : ℚ) * ((Nat.choose p (x.1 - p) : ℚ) * (Nat.choose q (x.2 - q) : ℚ))
        else 0) =
      if p + q ≤ m then
        (catalan p : ℚ) * (catalan q : ℚ) * (Nat.choose (p + q) (m - (p + q)) : ℚ)
      else 0 := by
    intro p _ q _
    by_cases hpq : p + q ≤ m
    · rw [if_pos hpq, ← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      have hbij : (∑ x ∈ (HasAntidiagonal.antidiagonal m).filter (fun x => p ≤ x.1 ∧ q ≤ x.2),
            (Nat.choose p (x.1 - p) : ℚ) * (Nat.choose q (x.2 - q) : ℚ)) =
          ∑ y ∈ HasAntidiagonal.antidiagonal (m - (p + q)),
            (Nat.choose p y.1 : ℚ) * (Nat.choose q y.2 : ℚ) := by
        refine Finset.sum_bij (fun x _ => (x.1 - p, x.2 - q)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx ⊢
          omega
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          exact Prod.ext (by omega) (by omega)
        · intro y hy
          simp only [HasAntidiagonal.mem_antidiagonal] at hy
          refine ⟨(y.1 + p, y.2 + q), ?_, ?_⟩
          · simp only [mem_filter, HasAntidiagonal.mem_antidiagonal]
            omega
          · exact Prod.ext (by omega) (by omega)
        · intro _ _; rfl
      rw [hbij]
      have hvn : Nat.choose (p + q) (m - (p + q)) =
          ∑ y ∈ HasAntidiagonal.antidiagonal (m - (p + q)), Nat.choose p y.1 * Nat.choose q y.2 :=
        Nat.add_choose_eq p q (m - (p + q))
      exact_mod_cast hvn.symm
    · rw [if_neg hpq]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxsum := HasAntidiagonal.mem_antidiagonal.mp hx
      have hnot : ¬ (p ≤ x.1 ∧ q ≤ x.2) := by omega
      rw [if_neg hnot]
  have hstep2 : (∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), ∑ x ∈ HasAntidiagonal.antidiagonal m,
        if p ≤ x.1 ∧ q ≤ x.2 then
          (catalan p : ℚ) * (catalan q : ℚ) * ((Nat.choose p (x.1 - p) : ℚ) * (Nat.choose q (x.2 - q) : ℚ))
        else 0) =
      ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
        if p + q ≤ m then
          (catalan p : ℚ) * (catalan q : ℚ) * (Nat.choose (p + q) (m - (p + q)) : ℚ)
        else 0 :=
    Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hvand p hp q hq
  rw [hstep2]
  -- Group by r = p + q
  have hgroup : (∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
        if p + q ≤ m then
          (catalan p : ℚ) * (catalan q : ℚ) * (Nat.choose (p + q) (m - (p + q)) : ℚ)
        else 0) =
      ∑ r ∈ range (m + 1),
        (∑ y ∈ HasAntidiagonal.antidiagonal r, (catalan y.1 : ℚ) * (catalan y.2 : ℚ)) *
          (Nat.choose r (m - r) : ℚ) := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter]
    have hsigma : (∑ r ∈ range (m + 1),
        (∑ y ∈ HasAntidiagonal.antidiagonal r, (catalan y.1 : ℚ) * (catalan y.2 : ℚ)) *
          (Nat.choose r (m - r) : ℚ)) =
        ∑ r ∈ range (m + 1), ∑ y ∈ HasAntidiagonal.antidiagonal r,
          (catalan y.1 : ℚ) * (catalan y.2 : ℚ) * (Nat.choose r (m - r) : ℚ) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
    have hsigma2 : (∑ r ∈ range (m + 1), ∑ y ∈ HasAntidiagonal.antidiagonal r,
        (catalan y.1 : ℚ) * (catalan y.2 : ℚ) * (Nat.choose r (m - r) : ℚ)) =
        ∑ s ∈ (range (m + 1)).sigma (fun r => HasAntidiagonal.antidiagonal r),
          (catalan s.2.1 : ℚ) * (catalan s.2.2 : ℚ) * (Nat.choose s.1 (m - s.1) : ℚ) :=
      (Finset.sum_sigma (range (m + 1)) (fun r => HasAntidiagonal.antidiagonal r)
        (fun s => (catalan s.2.1 : ℚ) * (catalan s.2.2 : ℚ) * (Nat.choose s.1 (m - s.1) : ℚ))).symm
    rw [hsigma, hsigma2]
    refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, Finset.mem_product, mem_range, Finset.mem_sigma,
        HasAntidiagonal.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, trivial⟩
    · intro x₁ _ x₂ _ heq
      have := congrArg Sigma.snd heq
      exact this
    · intro s hs
      simp only [Finset.mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hs
      refine ⟨s.2, ?_, ?_⟩
      · simp only [mem_filter, Finset.mem_product, mem_range]
        omega
      · exact Sigma.ext hs.2 (heq_of_eq rfl)
    · intro _ _; rfl
  rw [hgroup]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  have hcat : catalan (r + 1) = ∑ y ∈ HasAntidiagonal.antidiagonal r, catalan y.1 * catalan y.2 :=
    catalan_succ' r
  exact_mod_cast hcat.symm

private lemma G_quad :
    PowerSeries.X * (1 + PowerSeries.X) * G ^ 2 = G - 1 := by
  rw [sq]
  ext n
  have hLHS_rew : PowerSeries.X * (1 + PowerSeries.X) * (G * G) =
      PowerSeries.X * (G * G) + PowerSeries.X * (PowerSeries.X * (G * G)) := by ring
  rw [hLHS_rew]
  cases n with
  | zero =>
    simp [G]
  | succ m =>
    cases m with
    | zero =>
      simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
        add_zero, PowerSeries.coeff_one, Nat.one_ne_zero, ↓reduceIte, sub_zero]
      rw [coeff_G_sq 0]
      simp [G, Finset.sum_range_succ, catalan]
    | succ m =>
      simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        Nat.succ_ne_zero, ↓reduceIte, sub_zero]
      rw [coeff_G_sq (m + 1), coeff_G_sq m]
      simp only [G, PowerSeries.coeff_mk]
      rw [Finset.sum_range_succ' (fun p => (catalan p : ℚ) * (Nat.choose p (m + 2 - p) : ℚ))]
      have h0 : Nat.choose 0 (m + 2 - 0) = 0 := Nat.choose_zero_succ (m + 1)
      rw [h0]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      conv_lhs => arg 1; rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [add_right_comm]
      congr 1
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
        have hsub1 : m + 1 - r = (m - r) + 1 := by omega
        have hsub2 : m + 2 - (r + 1) = (m - r) + 1 := by omega
        rw [hsub1, hsub2, Nat.choose_succ_succ]
        push_cast
        ring
      · simp

end OMA.S_oeis_a071356_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a071356.main := by
  have h1 := OMA.S_oeis_a071356_Proof.one_add_two_X_A
  have h2 := OMA.S_oeis_a071356_Proof.G_quad
  have h3 : (2 * PowerSeries.X) *
      (2 * PowerSeries.X ^ 2 * OMA.S_oeis_a071356.A ^ 2 -
        (1 - 2 * PowerSeries.X) * OMA.S_oeis_a071356.A + 1) = 0 := by
    have hmul : (1 + PowerSeries.X) *
        (PowerSeries.X * (1 + PowerSeries.X) * OMA.S_oeis_a071356_Proof.G ^ 2 -
          (OMA.S_oeis_a071356_Proof.G - 1)) = 0 := by
      rw [h2, sub_self, mul_zero]
    have hrew : (1 + PowerSeries.X) *
        (PowerSeries.X * (1 + PowerSeries.X) * OMA.S_oeis_a071356_Proof.G ^ 2 -
          (OMA.S_oeis_a071356_Proof.G - 1)) =
        PowerSeries.X * ((1 + PowerSeries.X) * OMA.S_oeis_a071356_Proof.G) ^ 2 -
          ((1 + PowerSeries.X) * OMA.S_oeis_a071356_Proof.G) + (1 + PowerSeries.X) := by ring
    rw [hrew, ← h1] at hmul
    linear_combination hmul
  have h2X : (2 * PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have h2 : (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) := rfl
    rw [h2] at h0
    have := congrArg (PowerSeries.coeff 1) h0
    simp at this
  exact (mul_eq_zero.mp h3).resolve_left h2X
