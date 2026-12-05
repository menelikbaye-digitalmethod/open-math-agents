import OMAReductions.R_Green2_green_2_lower_bound_sanders_R1

/- The 2-adic pruning and Balog-Szemeredi-Gowers auxiliary bounds are from the merged Green2 proof by @gdyan2022 and collaborators. A Turan estimate gives hereditary energy of order k to the power minus two. Counting the exits under successive doubling then provides a large set whose double misses Y. -/
namespace SandersFinite
open Finset Filter
open scoped Pointwise Combinatorics.Additive
private lemma disjoint_restrictedSumset_iff {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    Disjoint B.restrictedSumset A ↔ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ + b₂ ∉ A := by
  unfold Finset.restrictedSumset
  rw [Finset.disjoint_left]
  constructor
  · intro h b₁ hb₁ b₂ hb₂ hne hmem
    have hmem' : b₁ + b₂ ∈ Finset.image (fun p : G × G => p.1 + p.2) B.offDiag :=
      Finset.mem_image.2 ⟨(b₁, b₂), Finset.mem_offDiag.2 ⟨hb₁, hb₂, hne⟩, rfl⟩
    exact h hmem' hmem
  · intro h x hx hxA
    obtain ⟨⟨b₁, b₂⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hb₁, hb₂, hne⟩ := Finset.mem_offDiag.1 hp
    exact h b₁ hb₁ b₂ hb₂ hne hxA

private def IsSumming (k : ℕ) (A X : Finset ℤ) : Prop :=
  ∀ S ⊆ A, S.card = k → ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a + b ∈ X

private lemma isSumming_iff_no_sumfree {k : ℕ} {A X : Finset ℤ} :
    IsSumming k A X ↔ ¬ ∃ S ⊆ A, S.card = k ∧ Disjoint S.restrictedSumset X := by
  constructor
  · rintro h ⟨S, hSA, hSk, hdisj⟩
    obtain ⟨a, ha, b, hb, hne, hmem⟩ := h S hSA hSk
    exact (disjoint_restrictedSumset_iff X S).mp hdisj a ha b hb hne hmem
  · intro h S hSA hSk
    by_contra hno
    push Not at hno
    exact h ⟨S, hSA, hSk, (disjoint_restrictedSumset_iff X S).mpr hno⟩

private def HereditarilyEnergetic (ν : ℝ) (A : Finset ℤ) : Prop :=
  ∀ S ⊆ A, ν * (S.card : ℝ) ^ 4 ≤ (A.card : ℝ) * (E[S] : ℝ)

private noncomputable def v2Class (z : ℤ) : Option ℕ :=
  if z = 0 then none else some (padicValInt 2 z)

private lemma two_pow_dvd_of_v2Class_eq {z : ℤ} {m : ℕ} (h : v2Class z = some m) :
    (2 : ℤ) ^ m ∣ z ∧ ¬ ((2 : ℤ) ^ (m + 1) ∣ z) := by
  have hz : z ≠ 0 := by
    intro h0; simp [v2Class, h0] at h
  simp only [v2Class, hz, ↓reduceIte, Option.some.injEq] at h
  subst h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨padicValInt_dvd z, ?_⟩
  intro hdvd
  have hle := (padicValInt_dvd_iff (p := 2) (padicValInt 2 z + 1) z).mp hdvd
  rcases hle with rfl | hle
  · exact hz rfl
  · omega

private lemma v2Class_ultrametric {a₁ a₂ a₃ a₄ : ℤ} (heq : a₁ + a₂ = a₃ + a₄) :
    v2Class a₁ = v2Class a₂ ∨ v2Class a₁ = v2Class a₃ ∨ v2Class a₁ = v2Class a₄ ∨
    v2Class a₂ = v2Class a₃ ∨ v2Class a₂ = v2Class a₄ ∨ v2Class a₃ = v2Class a₄ := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨h12, h13, h14, h23, h24, h34⟩
  let vals : Finset ℕ := ({a₁, a₂, a₃, a₄} : Finset ℤ).filter (· ≠ 0) |>.image (padicValInt 2)
  have hvals_ne : vals.Nonempty := by
    by_cases h1 : a₁ = 0
    · have h2 : a₂ ≠ 0 := fun h2 => h12 (by simp [v2Class, h1, h2])
      exact ⟨padicValInt 2 a₂, Finset.mem_image.mpr ⟨a₂, Finset.mem_filter.mpr ⟨by simp, h2⟩, rfl⟩⟩
    · exact ⟨padicValInt 2 a₁, Finset.mem_image.mpr ⟨a₁, Finset.mem_filter.mpr ⟨by simp, h1⟩, rfl⟩⟩
  let m := vals.min' hvals_ne
  have hm_mem : m ∈ vals := Finset.min'_mem vals hvals_ne
  obtain ⟨u, hu_filt, hum⟩ := Finset.mem_image.mp hm_mem
  obtain ⟨hu_in, hu_ne⟩ := Finset.mem_filter.mp hu_filt
  have hdiv_other : ∀ x ∈ ({a₁, a₂, a₃, a₄} : Finset ℤ), v2Class x ≠ some m → (2 : ℤ) ^ (m + 1) ∣ x := by
    intro x hx hne
    by_cases hx0 : x = 0
    · subst hx0; exact dvd_zero _
    · have hx_val : padicValInt 2 x ∈ vals :=
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hx0⟩, rfl⟩
      have hge : m ≤ padicValInt 2 x := Finset.min'_le vals _ hx_val
      have hneq : padicValInt 2 x ≠ m := by
        intro he
        exact hne (by simp [v2Class, hx0, he])
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (padicValInt_dvd_iff (p := 2) (m + 1) x).mpr (Or.inr (by omega))
  have hu_v2 : v2Class u = some m := by simp [v2Class, hu_ne, hum]
  have hnot_u : ¬ ((2 : ℤ) ^ (m + 1) ∣ u) := (two_pow_dvd_of_v2Class_eq hu_v2).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
  rcases hu_in with rfl | rfl | rfl | rfl
  · have d2 := hdiv_other a₂ (by simp) (by rw [← hu_v2]; exact h12.symm)
    have d3 := hdiv_other a₃ (by simp) (by rw [← hu_v2]; exact h13.symm)
    have d4 := hdiv_other a₄ (by simp) (by rw [← hu_v2]; exact h14.symm)
    have hu_eq : u = a₃ + a₄ - a₂ := by omega
    exact hnot_u (hu_eq ▸ dvd_sub (dvd_add d3 d4) d2)
  · have d1 := hdiv_other a₁ (by simp) (by rw [← hu_v2]; exact h12)
    have d3 := hdiv_other a₃ (by simp) (by rw [← hu_v2]; exact h23.symm)
    have d4 := hdiv_other a₄ (by simp) (by rw [← hu_v2]; exact h24.symm)
    have hu_eq : u = a₃ + a₄ - a₁ := by omega
    exact hnot_u (hu_eq ▸ dvd_sub (dvd_add d3 d4) d1)
  · have d1 := hdiv_other a₁ (by simp) (by rw [← hu_v2]; exact h13)
    have d2 := hdiv_other a₂ (by simp) (by rw [← hu_v2]; exact h23)
    have d4 := hdiv_other a₄ (by simp) (by rw [← hu_v2]; exact h34.symm)
    have hu_eq : u = a₁ + a₂ - a₄ := by omega
    exact hnot_u (hu_eq ▸ dvd_sub (dvd_add d1 d2) d4)
  · have d1 := hdiv_other a₁ (by simp) (by rw [← hu_v2]; exact h14)
    have d2 := hdiv_other a₂ (by simp) (by rw [← hu_v2]; exact h24)
    have d3 := hdiv_other a₃ (by simp) (by rw [← hu_v2]; exact h34)
    have hu_eq : u = a₁ + a₂ - a₃ := by omega
    exact hnot_u (hu_eq ▸ dvd_sub (dvd_add d1 d2) d3)

private lemma twoAdic_energy_prune {A : Finset ℤ} {ν ε : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hHE : HereditarilyEnergetic ν A) :
    let heavy : Finset (Option ℕ) := (A.image v2Class).filter
      (fun c => ε ^ 2 * ν * (A.card : ℝ) < ((A.filter (fun z => v2Class z = c)).card : ℝ))
    let Alow : Finset ℤ := A.filter (fun z => v2Class z ∉ heavy)
    (Alow.card : ℝ) ≤ 3 * ε * (A.card : ℝ) ∧
    (heavy.card : ℝ) * (ε ^ 2 * ν) ≤ 1 := by
  classical
  intro heavy Alow
  have hheavy_card : (heavy.card : ℝ) * (ε ^ 2 * ν) ≤ 1 := by
    by_cases hA0 : A.card = 0
    · have : heavy = ∅ := by
        have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
        simp [heavy, hAe]
      simp [this]
    · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
      have hsum_le : ∑ c ∈ heavy, ((A.filter (fun z => v2Class z = c)).card : ℝ) ≤ (A.card : ℝ) := by
        have hdisj : (heavy : Set (Option ℕ)).PairwiseDisjoint (fun c => A.filter (fun z => v2Class z = c)) := by
          intro c₁ _ c₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact hne ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2)
        have hsub : heavy.biUnion (fun c => A.filter (fun z => v2Class z = c)) ⊆ A := by
          intro z hz
          obtain ⟨_, _, hzA⟩ := Finset.mem_biUnion.mp hz
          exact (Finset.mem_filter.mp hzA).1
        have hnat : ∑ c ∈ heavy, (A.filter (fun z => v2Class z = c)).card ≤ A.card := by
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card hsub
        exact_mod_cast hnat
      have hsum_gt : (heavy.card : ℝ) * (ε ^ 2 * ν * (A.card : ℝ)) ≤
          ∑ c ∈ heavy, ((A.filter (fun z => v2Class z = c)).card : ℝ) := by
        calc (heavy.card : ℝ) * (ε ^ 2 * ν * (A.card : ℝ))
            = ∑ _c ∈ heavy, (ε ^ 2 * ν * (A.card : ℝ)) := by simp
          _ ≤ ∑ c ∈ heavy, ((A.filter (fun z => v2Class z = c)).card : ℝ) :=
              Finset.sum_le_sum fun c hc => le_of_lt (Finset.mem_filter.mp hc).2
      have hmul : (heavy.card : ℝ) * (ε ^ 2 * ν) * (A.card : ℝ) ≤ 1 * (A.card : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_right hmul hApos
  refine ⟨?_, hheavy_card⟩
  let Q := ((Alow ×ˢ Alow) ×ˢ (Alow ×ˢ Alow)).filter (fun q => q.1.1 + q.2.1 = q.1.2 + q.2.2)
  have hEQ : E[Alow] = Q.card := rfl
  let Q12 := Q.filter (fun q => v2Class q.1.1 = v2Class q.2.1)
  let Q13 := Q.filter (fun q => v2Class q.1.1 = v2Class q.1.2)
  let Q14 := Q.filter (fun q => v2Class q.1.1 = v2Class q.2.2)
  let Q23 := Q.filter (fun q => v2Class q.2.1 = v2Class q.1.2)
  let Q24 := Q.filter (fun q => v2Class q.2.1 = v2Class q.2.2)
  let Q34 := Q.filter (fun q => v2Class q.1.2 = v2Class q.2.2)
  have hQ_sub : Q ⊆ Q12 ∪ Q13 ∪ Q14 ∪ Q23 ∪ Q24 ∪ Q34 := by
    intro q hq
    have heq := (Finset.mem_filter.mp hq).2
    have hor := v2Class_ultrametric heq
    simp only [Q12, Q13, Q14, Q23, Q24, Q34, Finset.mem_union, Finset.mem_filter]
    rcases hor with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hq, h⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, h⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hq, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hq, h⟩))
    · exact Or.inl (Or.inr ⟨hq, h⟩)
    · exact Or.inr ⟨hq, h⟩
  have hfiber_le : ∀ z ∈ Alow, ((Alow.filter (fun w => v2Class w = v2Class z)).card : ℝ) ≤
      ε ^ 2 * ν * (A.card : ℝ) := by
    intro z hz
    have hzA : z ∈ A := (Finset.mem_filter.mp hz).1
    have hnot : v2Class z ∉ heavy := (Finset.mem_filter.mp hz).2
    have himg : v2Class z ∈ A.image v2Class := Finset.mem_image_of_mem _ hzA
    have hle : ((A.filter (fun w => v2Class w = v2Class z)).card : ℝ) ≤ ε ^ 2 * ν * (A.card : ℝ) := by
      by_contra hgt
      push Not at hgt
      exact hnot (Finset.mem_filter.mpr ⟨himg, hgt⟩)
    have hsub : Alow.filter (fun w => v2Class w = v2Class z) ⊆ A.filter (fun w => v2Class w = v2Class z) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hle
  let pairCount : Finset (ℤ × ℤ × ℤ) := (Alow ×ˢ (Alow ×ˢ Alow)).filter (fun t => v2Class t.1 = v2Class t.2.1)
  have hpairCount_le : (pairCount.card : ℝ) ≤ ε ^ 2 * ν * (A.card : ℝ) * (Alow.card : ℝ) ^ 2 := by
    have hcard_eq : pairCount.card = ∑ a ∈ Alow, ∑ _c ∈ Alow, (Alow.filter (fun b => v2Class a = v2Class b)).card := by
      have h1 : pairCount.card = ∑ a ∈ Alow, ((Alow ×ˢ Alow).filter (fun bc => v2Class a = v2Class bc.1)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.card_filter]
    have hcard_eqR : (pairCount.card : ℝ) =
        ∑ a ∈ Alow, ∑ _c ∈ Alow, ((Alow.filter (fun b => v2Class b = v2Class a)).card : ℝ) := by
      rw [hcard_eq]; push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      congr 2; ext b; simp [eq_comm]
    rw [hcard_eqR]
    calc ∑ a ∈ Alow, ∑ _c ∈ Alow, ((Alow.filter (fun b => v2Class b = v2Class a)).card : ℝ)
        ≤ ∑ _a ∈ Alow, ∑ _c ∈ Alow, (ε ^ 2 * ν * (A.card : ℝ)) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun _ _ => hfiber_le a ha
      _ = ε ^ 2 * ν * (A.card : ℝ) * (Alow.card : ℝ) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hle_pc : ∀ (P : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
      (f : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ × ℤ × ℤ),
      (∀ q ∈ P, f q ∈ pairCount) → Set.InjOn f (P : Set _) → P.card ≤ pairCount.card :=
    fun P f hm hi => Finset.card_le_card_of_injOn f hm hi
  have h12 : Q12.card ≤ pairCount.card := hle_pc Q12 (fun q => (q.1.1, q.2.1, q.1.2))
    (fun q hq => by
      obtain ⟨hqQ, hv⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hqQ
      obtain ⟨h1, h3⟩ := Finset.mem_product.mp hqP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).1,
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h3).1, (Finset.mem_product.mp h1).2⟩⟩, hv⟩)
    (fun q₁ hq₁ q₂ hq₂ h => by
      dsimp only at h
      have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      have ha : q₁.1.1 = q₂.1.1 := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
      have hb : q₁.2.1 = q₂.2.1 := congrArg (fun t => t.2.1) h
      have hc : q₁.1.2 = q₂.1.2 := congrArg (fun t => t.2.2) h
      have hd : q₁.2.2 = q₂.2.2 := by omega
      exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd))
  have h13 : Q13.card ≤ pairCount.card := hle_pc Q13 (fun q => (q.1.1, q.1.2, q.2.1))
    (fun q hq => by
      obtain ⟨hqQ, hv⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hqQ
      obtain ⟨h1, h3⟩ := Finset.mem_product.mp hqP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).1,
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2, (Finset.mem_product.mp h3).1⟩⟩, hv⟩)
    (fun q₁ hq₁ q₂ hq₂ h => by
      dsimp only at h
      have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      have ha : q₁.1.1 = q₂.1.1 := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
      have hc : q₁.1.2 = q₂.1.2 := congrArg (fun t => t.2.1) h
      have hb : q₁.2.1 = q₂.2.1 := congrArg (fun t => t.2.2) h
      have hd : q₁.2.2 = q₂.2.2 := by omega
      exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd))
  have h14 : Q14.card ≤ pairCount.card := hle_pc Q14 (fun q => (q.1.1, q.2.2, q.2.1))
    (fun q hq => by
      obtain ⟨hqQ, hv⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hqQ
      obtain ⟨h1, h3⟩ := Finset.mem_product.mp hqP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).1,
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h3).2, (Finset.mem_product.mp h3).1⟩⟩, hv⟩)
    (fun q₁ hq₁ q₂ hq₂ h => by
      dsimp only at h
      have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      have ha : q₁.1.1 = q₂.1.1 := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
      have hd : q₁.2.2 = q₂.2.2 := congrArg (fun t => t.2.1) h
      have hb : q₁.2.1 = q₂.2.1 := congrArg (fun t => t.2.2) h
      have hc : q₁.1.2 = q₂.1.2 := by omega
      exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd))
  have h23 : Q23.card ≤ pairCount.card := hle_pc Q23 (fun q => (q.2.1, q.1.2, q.1.1))
    (fun q hq => by
      obtain ⟨hqQ, hv⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hqQ
      obtain ⟨h1, h3⟩ := Finset.mem_product.mp hqP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp h3).1,
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2, (Finset.mem_product.mp h1).1⟩⟩, hv⟩)
    (fun q₁ hq₁ q₂ hq₂ h => by
      dsimp only at h
      have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      have hb : q₁.2.1 = q₂.2.1 := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
      have hc : q₁.1.2 = q₂.1.2 := congrArg (fun t => t.2.1) h
      have ha : q₁.1.1 = q₂.1.1 := congrArg (fun t => t.2.2) h
      have hd : q₁.2.2 = q₂.2.2 := by omega
      exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd))
  have h24 : Q24.card ≤ pairCount.card := hle_pc Q24 (fun q => (q.2.1, q.2.2, q.1.1))
    (fun q hq => by
      obtain ⟨hqQ, hv⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hqQ
      obtain ⟨h1, h3⟩ := Finset.mem_product.mp hqP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp h3).1,
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h3).2, (Finset.mem_product.mp h1).1⟩⟩, hv⟩)
    (fun q₁ hq₁ q₂ hq₂ h => by
      dsimp only at h
      have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      have hb : q₁.2.1 = q₂.2.1 := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
      have hd : q₁.2.2 = q₂.2.2 := congrArg (fun t => t.2.1) h
      have ha : q₁.1.1 = q₂.1.1 := congrArg (fun t => t.2.2) h
      have hc : q₁.1.2 = q₂.1.2 := by omega
      exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd))
  have h34 : Q34.card ≤ pairCount.card := hle_pc Q34 (fun q => (q.1.2, q.2.2, q.1.1))
    (fun q hq => by
      obtain ⟨hqQ, hv⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hqQ
      obtain ⟨h1, h3⟩ := Finset.mem_product.mp hqP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).2,
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp h3).2, (Finset.mem_product.mp h1).1⟩⟩, hv⟩)
    (fun q₁ hq₁ q₂ hq₂ h => by
      dsimp only at h
      have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      have hc : q₁.1.2 = q₂.1.2 := congrArg (fun t : ℤ × ℤ × ℤ => t.1) h
      have hd : q₁.2.2 = q₂.2.2 := congrArg (fun t => t.2.1) h
      have ha : q₁.1.1 = q₂.1.1 := congrArg (fun t => t.2.2) h
      have hb : q₁.2.1 = q₂.2.1 := by omega
      exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd))
  have hQ_le : Q.card ≤ 6 * pairCount.card := by
    have h1 := Finset.card_le_card hQ_sub
    have u1 := Finset.card_union_le (Q12 ∪ Q13 ∪ Q14 ∪ Q23 ∪ Q24) Q34
    have u2 := Finset.card_union_le (Q12 ∪ Q13 ∪ Q14 ∪ Q23) Q24
    have u3 := Finset.card_union_le (Q12 ∪ Q13 ∪ Q14) Q23
    have u4 := Finset.card_union_le (Q12 ∪ Q13) Q14
    have u5 := Finset.card_union_le Q12 Q13
    omega
  have hE_ub : (E[Alow] : ℝ) ≤ 6 * ε ^ 2 * ν * (A.card : ℝ) * (Alow.card : ℝ) ^ 2 := by
    rw [hEQ]
    calc (Q.card : ℝ) ≤ 6 * (pairCount.card : ℝ) := by exact_mod_cast hQ_le
      _ ≤ 6 * (ε ^ 2 * ν * (A.card : ℝ) * (Alow.card : ℝ) ^ 2) := by linarith
      _ = 6 * ε ^ 2 * ν * (A.card : ℝ) * (Alow.card : ℝ) ^ 2 := by ring
  have hE_lb : ν * (Alow.card : ℝ) ^ 4 ≤ (A.card : ℝ) * (E[Alow] : ℝ) :=
    hHE Alow (Finset.filter_subset _ _)
  have hsq : (Alow.card : ℝ) ^ 2 ≤ (3 * ε * (A.card : ℝ)) ^ 2 := by
    by_cases h0 : Alow.card = 0
    · simp [h0]; positivity
    · have hpos : (0 : ℝ) < (Alow.card : ℝ) ^ 2 := by positivity
      have h1 : ν * (Alow.card : ℝ) ^ 4 ≤ 6 * ε ^ 2 * ν * (A.card : ℝ) ^ 2 * (Alow.card : ℝ) ^ 2 := by
        calc ν * (Alow.card : ℝ) ^ 4 ≤ (A.card : ℝ) * (E[Alow] : ℝ) := hE_lb
          _ ≤ (A.card : ℝ) * (6 * ε ^ 2 * ν * (A.card : ℝ) * (Alow.card : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hE_ub (Nat.cast_nonneg _)
          _ = 6 * ε ^ 2 * ν * (A.card : ℝ) ^ 2 * (Alow.card : ℝ) ^ 2 := by ring
      have h2 : (Alow.card : ℝ) ^ 2 ≤ 6 * ε ^ 2 * (A.card : ℝ) ^ 2 := by
        have hmul : (Alow.card : ℝ) ^ 2 * (ν * (Alow.card : ℝ) ^ 2) ≤
            (6 * ε ^ 2 * (A.card : ℝ) ^ 2) * (ν * (Alow.card : ℝ) ^ 2) := by linarith
        exact le_of_mul_le_mul_right hmul (mul_pos hν hpos)
      nlinarith
  nlinarith [Nat.cast_nonneg (α := ℝ) Alow.card, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) A.card)]

private def scale2Finset (j : ℕ) (S : Finset ℤ) : Finset ℤ :=
  S.image (fun x => (2 : ℤ) ^ j * x)

private lemma twoAdic_dilation_small {A S : Finset ℤ} {ν K κ : ℝ} {r : ℕ}
    (hν : 0 < ν) (hK : 1 ≤ K) (hκ : 0 < κ)
    (hHE_A : HereditarilyEnergetic ν A) (hHE_S : HereditarilyEnergetic ν S)
    (hSK : (S.card : ℝ) ≤ K * (A.card : ℝ))
    (hAbig : 10 ≤ κ * (A.card : ℝ))
    (hAll : ∀ j ∈ Finset.Icc 1 r, κ * (A.card : ℝ) ≤ ((scale2Finset j S ∩ A).card : ℝ)) :
    (r : ℝ) ≤ (100 * (1 + K) / κ) ^ 4 / ν ^ 2 := by
  classical
  let ε : ℝ := κ / (8 * (1 + K))
  have hε : 0 < ε := by positivity
  obtain ⟨hAlow, hIA⟩ := twoAdic_energy_prune hν hε hHE_A
  obtain ⟨hSlow, hIS⟩ := twoAdic_energy_prune hν hε hHE_S
  set IA := (A.image v2Class).filter (fun c => ε ^ 2 * ν * (A.card : ℝ) < ((A.filter (fun z => v2Class z = c)).card : ℝ))
  set IS := (S.image v2Class).filter (fun c => ε ^ 2 * ν * (S.card : ℝ) < ((S.filter (fun z => v2Class z = c)).card : ℝ))
  set Alow := A.filter (fun z => v2Class z ∉ IA)
  set Slow := S.filter (fun z => v2Class z ∉ IS)
  have hex : ∀ j ∈ Finset.Icc 1 r, ∃ i ∈ IA, ∃ i' ∈ IS, ∃ a b : ℕ, i = some a ∧ i' = some b ∧ a = j + b := by
    intro j hj
    let E := (scale2Finset j S ∩ A).filter (fun t => t ≠ 0 ∧ v2Class t ∈ IA ∧
      ∃ s ∈ S, (2 : ℤ) ^ j * s = t ∧ v2Class s ∈ IS)
    have hE_ne : E.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have hsub : scale2Finset j S ∩ A ⊆ ({0} : Finset ℤ) ∪ Alow ∪ scale2Finset j Slow := by
        intro t ht
        obtain ⟨htS, htA⟩ := Finset.mem_inter.mp ht
        obtain ⟨s, hsS, hst⟩ := Finset.mem_image.mp htS
        by_cases ht0 : t = 0
        · simp [ht0]
        · by_cases htv : v2Class t ∈ IA
          · by_cases hsv : v2Class s ∈ IS
            · exfalso
              have : t ∈ E := Finset.mem_filter.mpr ⟨ht, ht0, htv, s, hsS, hst, hsv⟩
              rw [hEmp] at this; exact Finset.notMem_empty _ this
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hsv⟩, hst⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htA, htv⟩))
      have hcard_le : ((scale2Finset j S ∩ A).card : ℝ) ≤ 1 + (Alow.card : ℝ) + (Slow.card : ℝ) := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (({0} : Finset ℤ) ∪ Alow) (scale2Finset j Slow)
        have h3 := Finset.card_union_le ({0} : Finset ℤ) Alow
        have h4 : (scale2Finset j Slow).card ≤ Slow.card := Finset.card_image_le
        have h5 : (({0} : Finset ℤ)).card = 1 := Finset.card_singleton 0
        have hnat : (scale2Finset j S ∩ A).card ≤ 1 + Alow.card + Slow.card := by omega
        exact_mod_cast hnat
      have hSlow' : (Slow.card : ℝ) ≤ 3 * ε * K * (A.card : ℝ) := by
        calc (Slow.card : ℝ) ≤ 3 * ε * (S.card : ℝ) := hSlow
          _ ≤ 3 * ε * (K * (A.card : ℝ)) := mul_le_mul_of_nonneg_left hSK (by positivity)
          _ = 3 * ε * K * (A.card : ℝ) := by ring
      have h3eps : 3 * ε * (A.card : ℝ) + 3 * ε * K * (A.card : ℝ) = (3 / 8) * κ * (A.card : ℝ) := by
        dsimp only [ε]; field_simp
      have hbig := hAll j hj
      linarith
    obtain ⟨t, htE⟩ := hE_ne
    obtain ⟨_, ht0, htIA, s, _, hst, hsIS⟩ := Finset.mem_filter.mp htE
    have hs0 : s ≠ 0 := by intro h0; subst h0; simp at hst; exact ht0 hst.symm
    have hvt : v2Class t = some (padicValInt 2 t) := by simp [v2Class, ht0]
    have hvs : v2Class s = some (padicValInt 2 s) := by simp [v2Class, hs0]
    refine ⟨v2Class t, htIA, v2Class s, hsIS, padicValInt 2 t, padicValInt 2 s, hvt, hvs, ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← hst, padicValInt.mul (pow_ne_zero j (by norm_num)) hs0]
    have hpow2 : padicValInt 2 ((2 : ℤ) ^ j) = j := by
      have hcast : ((2 : ℤ) ^ j) = ((2 ^ j : ℕ) : ℤ) := by norm_cast
      rw [hcast, padicValInt.of_nat, padicValNat.prime_pow]
    rw [hpow2]
  choose fi hfi fi' hfi' fa fb hfa hfb hfab using hex
  have hinj : (Finset.Icc 1 r).card ≤ (IA ×ˢ IS).card := by
    refine Finset.card_le_card_of_injOn (fun j => if hj : j ∈ Finset.Icc 1 r then (fi j hj, fi' j hj) else (none, none)) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe] at hj
      dsimp only
      rw [dif_pos hj]
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hfi j hj, hfi' j hj⟩)
    · intro j₁ hj₁ j₂ hj₂ hEq
      rw [Finset.mem_coe] at hj₁ hj₂
      dsimp only at hEq
      rw [dif_pos hj₁, dif_pos hj₂, Prod.mk.injEq] at hEq
      have ha : fa j₁ hj₁ = fa j₂ hj₂ := Option.some.inj ((hfa j₁ hj₁).symm.trans (hEq.1.trans (hfa j₂ hj₂)))
      have hb : fb j₁ hj₁ = fb j₂ hj₂ := Option.some.inj ((hfb j₁ hj₁).symm.trans (hEq.2.trans (hfb j₂ hj₂)))
      have e1 := hfab j₁ hj₁
      have e2 := hfab j₂ hj₂
      omega
  have hr_le : (r : ℝ) ≤ (IA.card : ℝ) * (IS.card : ℝ) := by
    have h1 : r ≤ IA.card * IS.card := by
      simpa [Nat.card_Icc, Finset.card_product] using hinj
    exact_mod_cast h1
  have hIA' : (IA.card : ℝ) ≤ 1 / (ε ^ 2 * ν) := by
    rw [le_div_iff₀ (by positivity)]; exact hIA
  have hIS' : (IS.card : ℝ) ≤ 1 / (ε ^ 2 * ν) := by
    rw [le_div_iff₀ (by positivity)]; exact hIS
  have h1 : (r : ℝ) ≤ (1 / (ε ^ 2 * ν)) * (1 / (ε ^ 2 * ν)) :=
    hr_le.trans (mul_le_mul hIA' hIS' (Nat.cast_nonneg _) (by positivity))
  have h2 : (1 / (ε ^ 2 * ν)) * (1 / (ε ^ 2 * ν)) = (8 * (1 + K) / κ) ^ 4 / ν ^ 2 := by
    dsimp only [ε]; field_simp
  rw [h2] at h1
  refine h1.trans ?_
  have h8 : 8 * (1 + K) / κ ≤ 100 * (1 + K) / κ := by
    apply div_le_div_of_nonneg_right _ hκ.le; linarith
  gcongr
private lemma addEnergy_eq_sum_sq_rep (A : Finset ℤ) :
    E[A] = ∑ s ∈ A + A, (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card) ^ 2 := by
  classical
  let rep : ℤ → Finset (ℤ × ℤ) := fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)
  have h1 : E[A] = (Finset.sigma (A + A) (fun s => rep s ×ˢ rep s)).card := by
    refine Finset.card_bij
      (fun q _ => ⟨q.1.1 + q.2.1, ((q.1.1, q.2.1), (q.1.2, q.2.2))⟩) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqP, hqEq⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqP
      obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp h1
      obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp h2
      refine Finset.mem_sigma.mpr ⟨Finset.add_mem_add ha1 hb1, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, hb1⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha2, hb2⟩, hqEq.symm⟩
    · intro q₁ _ q₂ _ h
      have hfst : ((q₁.1.1, q₁.2.1), (q₁.1.2, q₁.2.2)) = ((q₂.1.1, q₂.2.1), (q₂.1.2, q₂.2.2)) := by
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have h11 : q₁.1.1 = q₂.1.1 := congrArg (fun t => t.1.1) hfst
      have h21 : q₁.2.1 = q₂.2.1 := congrArg (fun t => t.1.2) hfst
      have h12 : q₁.1.2 = q₂.1.2 := congrArg (fun t => t.2.1) hfst
      have h22 : q₁.2.2 = q₂.2.2 := congrArg (fun t => t.2.2) hfst
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    · rintro ⟨s, ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩⟩ hm
      obtain ⟨_, hp⟩ := Finset.mem_sigma.mp hm
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hp1A, heq1⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2A, heq2⟩ := Finset.mem_filter.mp hp2
      obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp hp1A
      obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp hp2A
      refine ⟨((a1, a2), (b1, b2)), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨ha1, ha2⟩, Finset.mem_product.mpr ⟨hb1, hb2⟩⟩,
          heq1.trans heq2.symm⟩
      · exact Sigma.ext heq1 (heq_of_eq rfl)
  rw [h1, Finset.card_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_product, sq]

private lemma bsg_paths_diff_bound {A Spop NL0 : Finset ℤ} {δ γ : ℝ}
    (hA : A.Nonempty) (hδ : 0 < δ) (hγ : 0 < γ)
    (hNL0_ge : (δ / 2) * (A.card : ℝ) ≤ (NL0.card : ℝ))
    (hY0_le : ∑ a ∈ NL0,
      ((NL0.filter (fun a' =>
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ))).card : ℝ) ≤ (1 / 8) * (NL0.card : ℝ) ^ 2) :
    ∃ A' ⊆ NL0, A'.Nonempty ∧
      (δ / 4) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (A.card : ℝ) ^ 3) ≤ (Spop.card : ℝ) ^ 4 := by
  classical
  let n : ℕ := A.card
  let NR : ℤ → Finset ℤ := fun a => A.filter (fun b => a + b ∈ Spop)
  let bad : ℤ → ℤ → Prop := fun a1 a2 => ((NR a1 ∩ NR a2).card : ℝ) < γ * (n : ℝ)
  have hbad_symm : ∀ a1 a2, bad a1 a2 ↔ bad a2 a1 := fun a1 a2 => by simp only [bad, Finset.inter_comm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hNL0_pos : (0 : ℝ) < (NL0.card : ℝ) := by nlinarith
  let A' : Finset ℤ := NL0.filter (fun a => ((NL0.filter (fun a' => bad a a')).card : ℝ) ≤
    (1 / 4) * (NL0.card : ℝ))
  have hA'_sub_NL : A' ⊆ NL0 := Finset.filter_subset _ _
  have hA'_card : (1 / 2) * (NL0.card : ℝ) ≤ (A'.card : ℝ) := by
    let badV : Finset ℤ := NL0 \ A'
    have hbadV_sum : (badV.card : ℝ) * ((1 / 4) * (NL0.card : ℝ)) ≤ (1 / 8) * (NL0.card : ℝ) ^ 2 := by
      calc (badV.card : ℝ) * ((1 / 4) * (NL0.card : ℝ))
          = ∑ _a ∈ badV, ((1 / 4) * (NL0.card : ℝ)) := by simp
        _ ≤ ∑ a ∈ badV, ((NL0.filter (fun a' => bad a a')).card : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            obtain ⟨haNL, haNot⟩ := Finset.mem_sdiff.mp ha
            by_contra hlt; push Not at hlt
            exact haNot (Finset.mem_filter.mpr ⟨haNL, hlt.le⟩)
        _ ≤ ∑ a ∈ NL0, ((NL0.filter (fun a' => bad a a')).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ (1 / 8) * (NL0.card : ℝ) ^ 2 := hY0_le
    have hbadV_le : (badV.card : ℝ) ≤ (1 / 2) * (NL0.card : ℝ) := by nlinarith
    have hpart : (A'.card : ℝ) + (badV.card : ℝ) = (NL0.card : ℝ) := by
      have hcard : badV.card + A'.card = NL0.card := Finset.card_sdiff_add_card_eq_card hA'_sub_NL
      exact_mod_cast (show A'.card + badV.card = NL0.card by omega)
    linarith
  have hA'_ge_n : (δ / 4) * (n : ℝ) ≤ (A'.card : ℝ) := by linarith
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (A'.card : ℝ) := by nlinarith
    exact_mod_cast this)
  let Q4 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (Spop ×ˢ Spop) ×ˢ (Spop ×ˢ Spop)
  let fib : ℤ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    fun d => Q4.filter (fun q => q.1.1 - q.1.2 + q.2.1 - q.2.2 = d)
  have hfib_lb : ∀ d ∈ A' - A', (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3 ≤ ((fib d).card : ℝ) := by
    intro d hd
    obtain ⟨a1, ha1, a2, ha2, hda⟩ := Finset.mem_sub.mp hd
    let good3 : Finset ℤ := NL0.filter (fun a3 => ¬ bad a1 a3 ∧ ¬ bad a3 a2)
    have hgood3_card : (1 / 2) * (NL0.card : ℝ) ≤ (good3.card : ℝ) := by
      let B1 : Finset ℤ := NL0.filter (fun a3 => bad a1 a3)
      let B2 : Finset ℤ := NL0.filter (fun a3 => bad a2 a3)
      have hB1 : (B1.card : ℝ) ≤ (1 / 4) * (NL0.card : ℝ) := (Finset.mem_filter.mp ha1).2
      have hB2 : (B2.card : ℝ) ≤ (1 / 4) * (NL0.card : ℝ) := (Finset.mem_filter.mp ha2).2
      have hsub : NL0 \ good3 ⊆ B1 ∪ B2 := by
        intro a3 ha3
        obtain ⟨ha3NL, ha3not⟩ := Finset.mem_sdiff.mp ha3
        simp only [good3, Finset.mem_filter, not_and, not_not] at ha3not
        by_cases h1 : bad a1 a3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha3NL, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha3NL, (hbad_symm a3 a2).mp (ha3not ha3NL h1)⟩)
      have hdiff_le : ((NL0 \ good3).card : ℝ) ≤ (1 / 2) * (NL0.card : ℝ) := by
        have hnat : (NL0 \ good3).card ≤ B1.card + B2.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
        have hR : ((NL0 \ good3).card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hpart : (good3.card : ℝ) + ((NL0 \ good3).card : ℝ) = (NL0.card : ℝ) := by
        have hcard : (NL0 \ good3).card + good3.card = NL0.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ NL0)
        exact_mod_cast (show good3.card + (NL0 \ good3).card = NL0.card by omega)
      linarith
    let paths : Finset (Σ _ : ℤ, ℤ × ℤ) :=
      Finset.sigma good3 (fun a3 => (NR a1 ∩ NR a3) ×ˢ (NR a3 ∩ NR a2))
    have hpaths_card : (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3 ≤ (paths.card : ℝ) := by
      have hpeq : (paths.card : ℝ) =
          ∑ a3 ∈ good3, (((NR a1 ∩ NR a3).card : ℝ) * ((NR a3 ∩ NR a2).card : ℝ)) := by
        rw [Finset.card_sigma]; push_cast
        refine Finset.sum_congr rfl fun a3 _ => ?_
        rw [Finset.card_product]; push_cast; rfl
      rw [hpeq]
      calc (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3
          ≤ (good3.card : ℝ) * (γ * (n : ℝ) * (γ * (n : ℝ))) := by
            have hg : (δ / 4) * (n : ℝ) ≤ (good3.card : ℝ) := by linarith
            have h1 : (δ / 4) * (n : ℝ) * (γ ^ 2 * (n : ℝ) ^ 2) ≤ (good3.card : ℝ) * (γ ^ 2 * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hg (mul_nonneg (sq_nonneg γ) (sq_nonneg _))
            linarith
        _ = ∑ _a3 ∈ good3, ((γ * (n : ℝ)) * (γ * (n : ℝ))) := by simp
        _ ≤ ∑ a3 ∈ good3, (((NR a1 ∩ NR a3).card : ℝ) * ((NR a3 ∩ NR a2).card : ℝ)) := by
            refine Finset.sum_le_sum fun a3 ha3 => ?_
            obtain ⟨_, hnb1, hnb2⟩ := Finset.mem_filter.mp ha3
            have h1 : γ * (n : ℝ) ≤ ((NR a1 ∩ NR a3).card : ℝ) := not_lt.mp hnb1
            have h2 : γ * (n : ℝ) ≤ ((NR a3 ∩ NR a2).card : ℝ) := not_lt.mp hnb2
            exact mul_le_mul h1 h2 (mul_nonneg hγ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hinj : paths.card ≤ (fib d).card := by
      refine Finset.card_le_card_of_injOn
        (fun t => ((a1 + t.2.1, t.1 + t.2.1), (t.1 + t.2.2, a2 + t.2.2))) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe] at ht ⊢
        obtain ⟨_, hp⟩ := Finset.mem_sigma.mp ht
        obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hp
        obtain ⟨h11, h13⟩ := Finset.mem_inter.mp hb1
        obtain ⟨h32, h22⟩ := Finset.mem_inter.mp hb2
        have hs1 : a1 + t.2.1 ∈ Spop := (Finset.mem_filter.mp h11).2
        have hs2 : t.1 + t.2.1 ∈ Spop := (Finset.mem_filter.mp h13).2
        have hs3 : t.1 + t.2.2 ∈ Spop := (Finset.mem_filter.mp h32).2
        have hs4 : a2 + t.2.2 ∈ Spop := (Finset.mem_filter.mp h22).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hs1, hs2⟩, Finset.mem_product.mpr ⟨hs3, hs4⟩⟩, ?_⟩
        dsimp only; omega
      · intro t1 _ t2 _ h
        dsimp only at h
        have e1 : a1 + t1.2.1 = a1 + t2.2.1 := congrArg (fun q => q.1.1) h
        have e2 : t1.1 + t1.2.1 = t2.1 + t2.2.1 := congrArg (fun q => q.1.2) h
        have e4 : a2 + t1.2.2 = a2 + t2.2.2 := congrArg (fun q => q.2.2) h
        have hb1 : t1.2.1 = t2.2.1 := by omega
        have ha3 : t1.1 = t2.1 := by omega
        have hb2 : t1.2.2 = t2.2.2 := by omega
        cases t1; cases t2
        dsimp only at ha3 hb1 hb2
        subst ha3
        congr 1
        exact Prod.ext hb1 hb2
    exact hpaths_card.trans (by exact_mod_cast hinj)
  have hsum_fib : ∑ d ∈ A' - A', ((fib d).card : ℝ) ≤ (Spop.card : ℝ) ^ 4 := by
    have hdisj : ((A' - A' : Finset ℤ) : Set ℤ).PairwiseDisjoint fib := by
      intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
    have hsub : (A' - A').biUnion fib ⊆ Q4 := by
      intro q hq
      obtain ⟨_, _, hqf⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp hqf).1
    have hnat : ∑ d ∈ A' - A', (fib d).card ≤ Q4.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hQ4 : Q4.card = Spop.card ^ 4 := by
      simp only [Q4, Finset.card_product]; ring
    rw [hQ4] at hnat
    exact_mod_cast hnat
  refine ⟨A', hA'_sub_NL, hA'_ne, hA'_ge_n, ?_⟩
  calc ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3)
      = ∑ _d ∈ A' - A', ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3) := by simp
    _ ≤ ∑ d ∈ A' - A', ((fib d).card : ℝ) := Finset.sum_le_sum hfib_lb
    _ ≤ (Spop.card : ℝ) ^ 4 := hsum_fib

private lemma balog_szemeredi_gowers {A : Finset ℤ} {c : ℝ}
    (hA : A.Nonempty) (hc0 : 0 < c) (hE : c * (A.card : ℝ) ^ 3 ≤ (E[A] : ℝ)) :
    ∃ A' ⊆ A, A'.Nonempty ∧
      (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) ≤ (4194304 / c ^ 10) * (A'.card : ℝ) := by
  classical
  let n : ℕ := A.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let rep : ℤ → Finset (ℤ × ℤ) := fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)
  have hrep_le : ∀ s, (rep s).card ≤ n := by
    intro s
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p1 hp1 p2 hp2 h => ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1
    · have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
      exact Prod.ext h (by omega)
  have hsum_rep : ∑ s ∈ A + A, (rep s).card = n ^ 2 := by
    have h1 : (A ×ˢ A).card = ∑ s ∈ A + A, (rep s).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, rep, Finset.mem_filter]
        constructor
        · intro hp
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
          exact ⟨p.1 + p.2, Finset.add_mem_add ha hb, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [← h1, Finset.card_product, sq]
  let δ : ℝ := c / 2
  have hδ_pos : 0 < δ := by positivity
  let Spop : Finset ℤ := (A + A).filter (fun s => δ * (n : ℝ) ≤ ((rep s).card : ℝ))
  have hE_eq : (E[A] : ℝ) = ∑ s ∈ A + A, ((rep s).card : ℝ) ^ 2 := by
    rw [addEnergy_eq_sum_sq_rep]; push_cast; rfl
  have hnonpop : ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2 ≤ δ * (n : ℝ) ^ 3 := by
    calc ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2
        ≤ ∑ s ∈ (A + A) \ Spop, (δ * (n : ℝ)) * ((rep s).card : ℝ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          obtain ⟨hsA, hsnot⟩ := Finset.mem_sdiff.mp hs
          have hlt : ((rep s).card : ℝ) < δ * (n : ℝ) := by
            by_contra hge
            push Not at hge
            exact hsnot (Finset.mem_filter.mpr ⟨hsA, hge⟩)
          rw [sq]
          exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
      _ = δ * (n : ℝ) * ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ δ * (n : ℝ) * ∑ s ∈ A + A, ((rep s).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
      _ = δ * (n : ℝ) ^ 3 := by
          have : ∑ s ∈ A + A, ((rep s).card : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hsum_rep
          rw [this]; ring
  have hpop_sq : δ * (n : ℝ) ^ 3 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 := by
    have hsplit : ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2 + ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 =
        ∑ s ∈ A + A, ((rep s).card : ℝ) ^ 2 :=
      Finset.sum_sdiff (Finset.filter_subset (fun s => δ * (n : ℝ) ≤ ((rep s).card : ℝ)) (A + A))
    dsimp only [δ] at hnonpop ⊢
    linarith
  have hpop_sum : δ * (n : ℝ) ^ 2 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) := by
    have h1 : ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 ≤ (n : ℝ) * ∑ s ∈ Spop, ((rep s).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrep_le s) (Nat.cast_nonneg _)
    nlinarith
  have hSpop_card : (Spop.card : ℝ) * δ ≤ (n : ℝ) := by
    have h1 : (Spop.card : ℝ) * (δ * (n : ℝ)) ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) := by
      calc (Spop.card : ℝ) * (δ * (n : ℝ)) = ∑ _s ∈ Spop, (δ * (n : ℝ)) := by simp
        _ ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) :=
            Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
    have h2 : ∑ s ∈ Spop, ((rep s).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc ∑ s ∈ Spop, ((rep s).card : ℝ) ≤ ∑ s ∈ A + A, ((rep s).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ = (n : ℝ) ^ 2 := by exact_mod_cast hsum_rep
    nlinarith
  let G : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.1 + p.2 ∈ Spop)
  have hG_card : δ * (n : ℝ) ^ 2 ≤ (G.card : ℝ) := by
    have hG_eq : G.card = ∑ s ∈ Spop, (rep s).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [G, rep, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hs⟩; exact ⟨p.1 + p.2, hs, hp, rfl⟩
        · rintro ⟨s, hs, hp, hpeq⟩; exact ⟨hp, hpeq ▸ hs⟩
      · intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hG_eqR : (G.card : ℝ) = ∑ s ∈ Spop, ((rep s).card : ℝ) := by exact_mod_cast hG_eq
    linarith
  let NL : ℤ → Finset ℤ := fun b => A.filter (fun a => (a, b) ∈ G)
  let NR : ℤ → Finset ℤ := fun a => A.filter (fun b => (a, b) ∈ G)
  have hsum_NL : ∑ b ∈ A, ((NL b).card : ℝ) = (G.card : ℝ) := by
    have hnat : G.card = ∑ b ∈ A, (NL b).card := by
      simp only [G, NL, Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
      simp [Finset.mem_filter, Finset.mem_product, ha, hb]
    exact_mod_cast hnat.symm
  have hsum_NL_sq : δ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
    have hcs : (∑ b ∈ A, ((NL b).card : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
      have hnn : 0 ≤ ∑ a ∈ A, ∑ b ∈ A, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a ∈ A, ∑ b ∈ A, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 =
          2 * (n : ℝ) * ∑ a ∈ A, ((NL a).card : ℝ) ^ 2 - 2 * (∑ a ∈ A, ((NL a).card : ℝ)) ^ 2 := by
        have hsq : ∀ a b : ℤ, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 =
            ((NL a).card : ℝ) ^ 2 - 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) + ((NL b).card : ℝ) ^ 2 :=
          fun _ _ => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcross : ∑ a ∈ A, ∑ b ∈ A, 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) =
            2 * (∑ a ∈ A, ((NL a).card : ℝ)) ^ 2 := by
          have : ∑ a ∈ A, ∑ b ∈ A, 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) =
              2 * ∑ a ∈ A, ((NL a).card : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [this, ← Finset.sum_mul, sq]
        rw [hcross, ← Finset.mul_sum]
        dsimp only [n]
        ring
      linarith
    have h1 : (δ * (n : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
      calc (δ * (n : ℝ) ^ 2) ^ 2 ≤ (G.card : ℝ) ^ 2 := by gcongr
        _ = (∑ b ∈ A, ((NL b).card : ℝ)) ^ 2 := by rw [hsum_NL]
        _ ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := hcs
    nlinarith
  let γ : ℝ := δ ^ 2 / 16
  have hγ_pos : 0 < γ := by positivity
  let bad : ℤ → ℤ → Prop := fun a a' => (((NR a ∩ NR a').card : ℝ)) < γ * (n : ℝ)
  have hbad_symm : ∀ a a', bad a a' ↔ bad a' a := fun a a' => by
    simp only [bad, Finset.inter_comm]
  let Y : ℤ → ℕ := fun b => ((NL b ×ˢ NL b).filter (fun p => bad p.1 p.2)).card
  have hsum_Y : ∑ b ∈ A, (Y b : ℝ) ≤ γ * (n : ℝ) ^ 3 := by
    have hswap : ∑ b ∈ A, Y b = ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (NR p.1 ∩ NR p.2).card := by
      have h1 : ∀ b ∈ A, Y b = ∑ p ∈ A ×ˢ A, if bad p.1 p.2 ∧ (p.1, b) ∈ G ∧ (p.2, b) ∈ G then 1 else 0 := by
        intro b _
        have heq : (NL b ×ˢ NL b).filter (fun p => bad p.1 p.2) =
            (A ×ˢ A).filter (fun p => bad p.1 p.2 ∧ (p.1, b) ∈ G ∧ (p.2, b) ∈ G) := by
          ext ⟨a1, a2⟩
          simp only [NL, Finset.mem_filter, Finset.mem_product]
          tauto
        dsimp only [Y]
        rw [heq, Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb : bad p.1 p.2
      · simp only [hb, true_and, ↓reduceIte]
        have heq2 : NR p.1 ∩ NR p.2 = A.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G) := by
          ext b
          simp only [NR, Finset.mem_inter, Finset.mem_filter]
          tauto
        rw [heq2, Finset.card_filter]
      · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hswapR : ∑ b ∈ A, (Y b : ℝ) =
        ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((NR p.1 ∩ NR p.2).card : ℝ) := by
      exact_mod_cast hswap
    rw [hswapR]
    calc ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((NR p.1 ∩ NR p.2).card : ℝ)
        ≤ ∑ _p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (γ * (n : ℝ)) :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
      _ = (((A ×ˢ A).filter (fun p => bad p.1 p.2)).card : ℝ) * (γ * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A ×ˢ A).card : ℝ) * (γ * (n : ℝ)) := by
          have hγn : 0 ≤ γ * (n : ℝ) := mul_nonneg (by dsimp only [γ]; positivity) (Nat.cast_nonneg n)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hγn
      _ = γ * (n : ℝ) ^ 3 := by
          rw [Finset.card_product]; push_cast; ring
  have hex_b0 : ∃ b0 ∈ A, (1 / 16) * δ ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 - (Y b0 : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ b ∈ A, ((1 / 8) * ((NL b).card : ℝ) ^ 2 - (Y b : ℝ)) <
        ∑ _b ∈ A, ((1 / 16) * δ ^ 2 * (n : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hA hall
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
    dsimp only [γ] at hsum_Y
    linarith
  obtain ⟨b0, hb0A, hb0⟩ := hex_b0
  have hNL0_sq : (1 / 2) * δ ^ 2 * (n : ℝ) ^ 2 ≤ ((NL b0).card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (Y b0 : ℝ) := Nat.cast_nonneg _
    linarith
  have hNL0_ge : (δ / 2) * (n : ℝ) ≤ ((NL b0).card : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (NL b0).card]
  have hNL0_pos : (0 : ℝ) < ((NL b0).card : ℝ) := by nlinarith
  have hY0_le : (Y b0 : ℝ) ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (1 / 16) * δ ^ 2 * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) (sq_nonneg _)
    linarith
  have hY_sum : ∑ a ∈ NL b0,
      (((NL b0).filter (fun a' =>
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ))).card : ℝ) ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 := by
    have hY_eq : Y b0 = ∑ a ∈ NL b0, ((NL b0).filter (fun a' => bad a a')).card := by
      simp only [Y, Finset.card_filter, Finset.sum_product]
    have hY_eqR : (Y b0 : ℝ) = ∑ a ∈ NL b0, (((NL b0).filter (fun a' => bad a a')).card : ℝ) := by
      exact_mod_cast hY_eq
    have hNR_eq : ∀ a ∈ NL b0, NR a = A.filter (fun b => a + b ∈ Spop) := fun a ha => by
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      ext b; simp [NR, G, haA, Finset.mem_filter, Finset.mem_product]
    have hbad_eq : ∀ a ∈ NL b0, ∀ a' ∈ NL b0, bad a a' ↔
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ) := fun a ha a' ha' => by simp only [bad, hNR_eq a ha, hNR_eq a' ha', n]
    have hcongr : ∑ a ∈ NL b0, (((NL b0).filter (fun a' => bad a a')).card : ℝ) =
        ∑ a ∈ NL b0, (((NL b0).filter (fun a' =>
          (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
            γ * (A.card : ℝ))).card : ℝ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      congr 2; ext a'; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hbad_eq a ha a' h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hbad_eq a ha a' h1).mpr h2⟩⟩
    linarith
  obtain ⟨A', hA'_sub_NL, hA'_ne, hA'_ge_n, hdiff_bound⟩ :=
    bsg_paths_diff_bound hA hδ_pos hγ_pos hNL0_ge hY_sum
  have hA'_sub_A : A' ⊆ A := hA'_sub_NL.trans (Finset.filter_subset _ _)
  have hSpop4 : (Spop.card : ℝ) ^ 4 * δ ^ 4 ≤ (n : ℝ) ^ 4 := by
    calc (Spop.card : ℝ) ^ 4 * δ ^ 4 = ((Spop.card : ℝ) * δ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le) hSpop_card 4
  have hfinal_diff : ((A' - A').card : ℝ) ≤ (4194304 / c ^ 10) * (A'.card : ℝ) := by
    have h1 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hdiff_bound (pow_nonneg hδ_pos.le 4)
      have hlhs : ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3) * δ ^ 4 =
          ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 := by
        dsimp only [γ]; ring
      linarith
    have h2 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) ≤ (n : ℝ) := by
      have hpos3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      have : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 := by
        linarith
      exact le_of_mul_le_mul_right this hpos3
    have h3 : ((A' - A').card : ℝ) * (δ ^ 10 / 4096) ≤ (A'.card : ℝ) := by
      calc ((A' - A').card : ℝ) * (δ ^ 10 / 4096)
          = (δ / 4) * (((A' - A').card : ℝ) * (δ ^ 9 / 1024)) := by ring
        _ ≤ (δ / 4) * (n : ℝ) := mul_le_mul_of_nonneg_left h2 (div_nonneg hδ_pos.le (by norm_num))
        _ ≤ (A'.card : ℝ) := hA'_ge_n
    have heq : δ ^ 10 / 4096 = c ^ 10 / 4194304 := by dsimp only [δ]; ring
    rw [heq] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc0 10)]
    linarith
  refine ⟨A', hA'_sub_A, hA'_ne, ?_, hfinal_diff⟩
  dsimp only [δ] at hA'_ge_n
  linarith

end SandersFinite
open Finset Filter SimpleGraph
open scoped Pointwise Combinatorics.Additive
namespace SandersFinite

private theorem dense_pairs {k : ℕ} {A Y S : Finset ℤ} (hk : 2 ≤ k)
    (hSA : S ⊆ A) (hs : IsSumming k A Y) :
    S.card ^ 2 ≤ k * (S.card + ((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Y)).card) := by
  classical
  let G : SimpleGraph S := {
    Adj := fun x y => x ≠ y ∧ (x:ℤ) + y ∉ Y
    symm := ⟨fun x y h => ⟨h.1.symm, by simpa [add_comm] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let P := (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Y)
  have hf : G.CliqueFree (k+1) := by
    intro C hC
    obtain ⟨T, hTC, ht⟩ := Finset.exists_subset_card_eq (s := C) (n := k) (by rw [hC.2]; omega)
    let U := T.map (Function.Embedding.subtype _)
    have hUA : U ⊆ A := by
      rintro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
      exact hSA v.property
    obtain ⟨a, ha, b, hb, hab, hay⟩ := hs U hUA (by simpa [U] using ht)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hb
    have hne : v ≠ w := fun eq => hab (congrArg Subtype.val eq)
    exact (hC.1 (hTC hv) (hTC hw) hne).2 hay
  have ht := hf.card_edgeFinset_le
  change G.edgeFinset.card ≤ _ at ht
  rw [← SimpleGraph.card_edgeFinset_turanGraph] at ht
  have hh := (Nat.mul_le_mul_left (2*k) ht).trans (SimpleGraph.mul_card_edgeFinset_turanGraph_le)
  have hdarts := G.dart_card_eq_twice_card_edges
  have hm : Fintype.card S = S.card := Fintype.card_coe _
  rw [hm] at hh
  let enc (u : S × S) : G.Dart ⊕ (S ⊕ P) := by
    by_cases e : u.1 = u.2
    · exact Sum.inr (Sum.inl u.1)
    · by_cases h : (u.1:ℤ)+(u.2:ℤ) ∈ Y
      · exact Sum.inr (Sum.inr ⟨((u.1:ℤ),(u.2:ℤ)), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨u.1.2,u.2.2⟩,h⟩⟩)
      · exact Sum.inl ⟨u, e, h⟩
  let dec : G.Dart ⊕ (S ⊕ P) → ℤ × ℤ := fun z => match z with
    | Sum.inl v => (v.fst.val,v.snd.val)
    | Sum.inr (Sum.inl v) => (v.val,v.val)
    | Sum.inr (Sum.inr v) => v.val
  have he (u : S × S) : dec (enc u) = ((u.1:ℤ),(u.2:ℤ)) := by
    dsimp [enc]
    split_ifs with e h
    · simp [dec,e]
    · rfl
    · rfl
  have hi : Function.Injective enc := by
    intro a b h
    have h' := (he a).symm.trans ((congrArg dec h).trans (he b))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_coe, hdarts] at hc
  have bk : (k - 1) + 1 = k := by omega
  have hbound : k * (S.card ^ 2) ≤ (k-1)*S.card^2 + k*(S.card+P.card) := by
    calc k * (S.card ^ 2) ≤ k * (2 * G.edgeFinset.card + (S.card + P.card)) := by
          apply Nat.mul_le_mul_left; simpa [pow_two] using hc
      _ ≤ _ := by rw [Nat.mul_add]; have H : k * (2 * G.edgeFinset.card) = (2*k) * G.edgeFinset.card := by ring
                  rw [H]; exact Nat.add_le_add_right hh _
  nth_rw 1 [← bk] at hbound
  rw [Nat.add_mul, Nat.one_mul] at hbound
  exact Nat.le_of_add_le_add_left hbound

private theorem strong_energy {k : ℕ} {A Y : Finset ℤ} (hk : 2 ≤ k) (hY : (Y.card:ℝ) ≤ 2 * A.card)
    (hs : IsSumming k A Y) : HereditarilyEnergetic (1/(8*(k:ℝ)^2)) A := by
  intro S hSA
  let P := (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Y)
  have hcount : (S.card:ℝ)^2 ≤ k*(S.card+P.card:ℝ) := by exact_mod_cast dense_pairs hk hSA hs
  have hcs : (P.card:ℝ)^2 ≤ (Y.card:ℝ) * (E[S]:ℝ) := by exact_mod_cast Finset.card_sq_le_card_mul_addEnergy S S Y
  have heg : 0 ≤ (E[S]:ℝ) := by positivity
  have hAN : (S.card:ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hSA
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 < 8*(k:ℝ)^2 := by positivity
  rw [one_div, inv_mul_le_iff₀ hden]
  by_cases small : (S.card:ℝ) ≤ 2*k
  · have hE : (S.card:ℝ)^2 ≤ (E[S]:ℝ) := by exact_mod_cast Finset.le_addEnergy_self (s := S)
    have hfac : (S.card:ℝ)^2 ≤ (8*(k:ℝ)^2)*A.card := by
      calc (S.card:ℝ)^2 = S.card * (S.card:ℝ) := sq _
        _ ≤ (2*(k:ℝ))*A.card := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((k:ℝ)-1)]) (by positivity)
    calc (S.card:ℝ)^4 = (S.card:ℝ)^2 * (S.card:ℝ)^2 := by ring
      _ ≤ _ := by rw [←mul_assoc]; gcongr
  · have hmul := mul_nonneg (show 0 ≤ (S.card:ℝ) by positivity) (sub_nonneg.mpr (le_of_not_ge small))
    have hpair : (S.card:ℝ)^2 ≤ 2*k*P.card := by nlinarith
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (S.card:ℝ)^2) hpair 2
    have h2 := hcs.trans (mul_le_mul_of_nonneg_right hY heg)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(k:ℝ)^2 by positivity)
    nlinarith only [hsq,h3]
private theorem dilation_count (X Y : Finset ℤ) (j : ℕ) :
    X.card ≤ (scale2Finset j X ∩ X).card +
      j * ((X.filter (fun a => 2*a ∉ Y)).card + (Y \ X).card) := by
  classical
  let D := fun i => scale2Finset i X \ X
  let B := X.filter (fun a => 2 * a ∉ Y)
  have one : D 1 ⊆ B.image (2 * ·) ∪ (Y \ X) := by
    intro z hz
    obtain ⟨hi, no⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hi
    simp only [pow_one] at he
    by_cases h : z ∈ Y
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,no⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,by simpa only [he] using h⟩,he⟩)
  have hb1 : (D 1).card ≤ B.card + (Y \ X).card :=
    (Finset.card_le_card one).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le _))
  have step (i : ℕ) : D (i+1) ⊆ (D i).image (2*·) ∪ D 1 := by
    intro z hz
    obtain ⟨hi,no⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
    have eq : 2 * ((2:ℤ)^i * a) = z := by rw [← he, pow_succ]; ring
    by_cases h : (2:ℤ)^i*a ∈ X
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨_,h,by simpa using eq⟩,no⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,h⟩,eq⟩)
  have hj (i : ℕ) : (D i).card ≤ i * (B.card + (Y \ X).card) := by
    induction i with
    | zero => simp [D,scale2Finset]
    | succ i ih =>
      rw [Nat.succ_mul]
      exact (Finset.card_le_card (step i)).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans ih) hb1))
  have hs : (scale2Finset j X).card = X.card := by
    apply Finset.card_image_of_injective
    exact fun a b e => mul_left_cancel₀ (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0)) e
  have he := Finset.card_sdiff_add_card_inter (scale2Finset j X) X
  change (D j).card + (scale2Finset j X ∩ X).card = _ at he
  rw [hs] at he
  change _ ≤ _ + j * (B.card + _)
  have last := hj j
  omega

private theorem many_exits {k : ℕ} {X Y : Finset ℤ} (hk : 2 ≤ k)
    (hklarge : 4*(400^4*64+1) ≤ k) (hX : 20 ≤ X.card)
    (hXY : X ⊆ Y) (hY : (Y.card:ℝ) ≤ (1+((k:ℝ)^29)⁻¹)*X.card)
    (hens : HereditarilyEnergetic (1/(8*(k:ℝ)^2)) X) :
    (X.card:ℝ) ≤ (4*(400^4*64+1):ℝ) * (k:ℝ)^4 *
      (X.filter (fun x => 2*x ∉ Y)).card := by
  let d : ℕ := 400^4*64+1
  let r := d*k^4
  let B := X.filter (fun x => 2*x ∉ Y)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  have k0 : (0:ℝ) < k := by positivity
  have dh : (4:ℝ)*d ≤ k := by exact_mod_cast hklarge
  have dm : (0:ℝ) < d := by norm_num [d]
  have hr : (r:ℝ) = (d:ℝ)*(k:ℝ)^4 := by simp [r]
  obtain ⟨j,hj,hjbad⟩ : ∃ j ∈ Finset.Icc 1 r,
      ((scale2Finset j X ∩ X).card:ℝ) < (1/2:ℝ)*X.card := by
    by_contra! h
    have lib := twoAdic_dilation_small (A:=X) (S:=X) (K:=1) (κ:=1/2)
      (by positivity : 0 < 1/(8*(k:ℝ)^2)) le_rfl (by norm_num) hens hens
      (by simp) (by
        have H : (20:ℝ) ≤ X.card := by exact_mod_cast hX
        linarith) h
    have coef : (100*(1+(1:ℝ))/(1/2))^4 / (1/(8*(k:ℝ)^2))^2 =
        (400^4*64:ℝ)*(k:ℝ)^4 := by field_simp <;> ring
    have cd : (d:ℝ) = 400^4*64+1 := by norm_num [d]
    rw [coef,hr,cd] at lib
    nlinarith only [lib,show 0 < (k:ℝ)^4 by positivity]
  have jm : (j:ℝ) ≤ d*(k:ℝ)^4 := by rw [← hr]; exact_mod_cast (Finset.mem_Icc.mp hj).2
  have sub : ((Y\X).card:ℝ) ≤ ((k:ℝ)^29)⁻¹ * X.card := by
    rw [Finset.card_sdiff_of_subset hXY, Nat.cast_sub (Finset.card_le_card hXY)]
    linarith
  have pow : (4:ℝ)*d*(k:ℝ)^4 ≤ (k:ℝ)^29 := by
    calc 4*(d:ℝ)*(k:ℝ)^4 ≤ (k:ℝ)^1 * (k:ℝ)^4 := by rw [pow_one]; gcongr
      _ = (k:ℝ)^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ k1 (by decide : 5 ≤ 29)
  have gap : (4:ℝ)*d*(k:ℝ)^4 * ((Y\X).card:ℝ) ≤ X.card := by
    calc _ ≤ (k:ℝ)^29 * (((k:ℝ)^29)⁻¹ * X.card) := by gcongr
      _ = _ := by field_simp
  have all := dilation_count X Y j
  have allR : (X.card:ℝ) ≤ (scale2Finset j X ∩ X).card +
      (j:ℝ)*(B.card+(Y\X).card:ℝ) := by exact_mod_cast all
  have hm := mul_le_mul_of_nonneg_right jm
    (show 0 ≤ (B.card+(Y\X).card:ℝ) by positivity)
  have final : (X.card:ℝ) ≤ 4*(d:ℝ)*(k:ℝ)^4*B.card := by
    linarith only [allR, hjbad, hm, gap]
  norm_num [d,B] at final ⊢
  exact final
private lemma pluennecke_sub_bound {A : Finset ℤ} {K : ℝ} (hA : A.Nonempty)
    (hdbl : ((A - A).card : ℝ) ≤ K * (A.card : ℝ)) (m n : ℕ) :
    (((m • A - n • A).card : ℝ)) ≤ K ^ (m + n) * (A.card : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A m n
  have hR : (((m • A - n • A).card : ℝ)) ≤
      (((A - A).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdiv : ((A - A).card : ℝ) / (A.card : ℝ) ≤ K := (div_le_iff₀ hApos).mpr hdbl
  have hpow : (((A - A).card : ℝ) / (A.card : ℝ)) ^ (m + n) ≤ K ^ (m + n) :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hApos.le) hdiv (m + n)
  exact hR.trans (mul_le_mul_of_nonneg_right hpow hApos.le)

private theorem structural {k : ℕ} {X Y : Finset ℤ} (hk : 2 ≤ k)
    (hkbig : 4*(400^4*64+1) ≤ k) (hN : 20 ≤ X.card) (hXY : X ⊆ Y)
    (hY : (Y.card:ℝ) ≤ (1+((k:ℝ)^29)⁻¹)*X.card) (hs : IsSumming k X Y) :
    let U := (4*(400^4*64+1):ℝ)
    ∃ V ⊆ X, V.Nonempty ∧ (X.card:ℝ) ≤ (64*U^2) * (k:ℝ)^29 * V.card ∧
      ((V+V).card:ℝ) ≤ (4194304*(8*U)^10)^2 * (k:ℝ)^181 * V.card ∧
      Disjoint (V.image (2*·)) Y := by
  classical
  let U := (4*(400^4*64+1):ℝ)
  let B := X.filter (fun x => 2*x ∉ Y)
  have ku : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have k0 : (0:ℝ) < k := by positivity
  have U0 : 0 < U := by norm_num [U]
  have ky : ((k:ℝ)^29)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ku)
  have e := strong_energy hk (A:=X) (Y:=Y) (by
    calc (Y.card:ℝ) ≤ _ := hY
      _ ≤ 2*X.card := by gcongr; linarith) hs
  have bnd : (X.card:ℝ) ≤ U*(k:ℝ)^4*B.card := many_exits hk hkbig hN hXY hY e
  have bpos : (0:ℝ) < B.card := by
    by_contra! b
    have z : (B.card:ℝ) = 0 := le_antisymm b (by positivity)
    have m : (20:ℝ) ≤ X.card := by exact_mod_cast hN
    rw [z, mul_zero] at bnd
    linarith
  have bne : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast bpos)
  let c := 1 / (8 * U * (k:ℝ)^6)
  have cp : 0 < c := by dsimp [c]; positivity
  have den : 0 < 8*(k:ℝ)^2 := by positivity
  have den' : 0 < 8*U*(k:ℝ)^6 := by positivity
  have loc : c*(B.card:ℝ)^3 ≤ (E[B]:ℝ) := by
    have h := e B (Finset.filter_subset ..)
    rw [one_div, inv_mul_le_iff₀ den] at h
    have grow := mul_le_mul_of_nonneg_right bnd (show 0 ≤ (E[B]:ℝ) by positivity)
    have total := h.trans (mul_le_mul_of_nonneg_left grow den.le)
    dsimp [c]
    rw [one_div, inv_mul_le_iff₀ den']
    apply le_of_mul_le_mul_right (a := (B.card:ℝ)) _ bpos
    calc (B.card:ℝ)^3 * B.card = (B.card:ℝ)^4 := by ring
      _ ≤ _ := total
      _ = _ := by ring
  obtain ⟨V,hVB,hV,hcard,hdif⟩ := balog_szemeredi_gowers bne cp loc
  have siz : (B.card:ℝ) ≤ 64*U*(k:ℝ)^6*V.card := by
    have eq : c/8 = (64*U*(k:ℝ)^6)⁻¹ := by dsimp [c]; ring
    rw [eq, inv_mul_le_iff₀ (by positivity)] at hcard
    exact hcard
  have vb : (X.card:ℝ) ≤ 64*U^2*(k:ℝ)^10*V.card := by
    calc (X.card:ℝ) ≤ _ := bnd
      _ ≤ U*(k:ℝ)^4*(64*U*(k:ℝ)^6*V.card) := by gcongr
      _ = _ := by ring
  let K := 4194304*(8*U)^10*(k:ℝ)^60
  have bound : ((V-V).card:ℝ) ≤ K*V.card := by
    convert hdif using 1
    dsimp [K,c]
    field_simp <;> ring
  have dbl := pluennecke_sub_bound hV bound 2 0
  have d2 : ((V+V).card:ℝ) ≤ K^2*V.card := by
    simpa [two_nsmul] using dbl
  refine ⟨V,hVB.trans (Finset.filter_subset ..),hV,?_,?_,?_⟩
  · have h10 := pow_le_pow_right₀ ku (by decide : 10 ≤ 29)
    exact vb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10 (by positivity)) (by positivity))
  · calc ((V+V).card:ℝ) ≤ _ := d2
         _ = (4194304*(8*U)^10)^2*(k:ℝ)^120*V.card := by dsimp [K]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
           (pow_le_pow_right₀ ku (by decide : 120 ≤ 181)) (by positivity)) (by positivity)
  · refine Finset.disjoint_left.mpr ?_
    rintro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hVB hv)).2

end SandersFinite
open Finset Filter
open scoped Pointwise Combinatorics.Additive
theorem OMA.solution : OMA.R_Green2_green_2_lower_bound_sanders_R1.H1 := by
  let U := (4*(400^4*64+1):ℝ)
  refine ⟨64*U^2,(4194304*(8*U)^10)^2,by norm_num [U],by norm_num [U],?_⟩
  filter_upwards [eventually_ge_atTop (4*(400^4*64+1):ℕ)] with k hk
  intro X Y hXY hN hY hsum
  have hb : 20 ≤ X.card := by
    have h20 : 20 ≤ k := (by decide : 20 ≤ 4*(400^4*64+1)).trans hk
    have hs : (20:ℝ) ≤ k := by exact_mod_cast h20
    have he := Real.add_one_le_exp (k:ℝ)
    exact_mod_cast (by linarith : (20:ℝ) ≤ X.card)
  have hs : SandersFinite.IsSumming k X Y := by
    rw [SandersFinite.isSumming_iff_no_sumfree]
    rintro ⟨S,hS,hk',hD⟩
    exact hsum S hS hk' hD
  exact SandersFinite.structural ((by decide : 2 ≤ 4*(400^4*64+1)).trans hk) hk hb hXY hY hs
