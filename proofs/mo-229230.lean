import OMAStatements.S_mo_229230

/-!
Proof of MathOverflow #229230 ("Generalization of the Bollobas theorem in extremal set theory").

Let `A_0, ..., A_{n-1}` and `B_0, ..., B_{n-1}` be subsets of `Fin r` with `t + 1 ≤ n` such that
`Disjoint (A i) (B j) ↔ ∃ k ≤ t, j.1 = (i.1 + k) % n`.
- If `n = t + 1`, each binomial reciprocal is `≤ 1`, so the sum is `≤ n = t + 1`.
- If `t + 2 ≤ n ≤ 2 * t + 1`, every `A i` and `B i` is nonempty, so each binomial coefficient is
  `≥ 2` and the sum is `≤ n / 2 ≤ t + 1`.
- If `2 * t + 2 ≤ n`, averaging over uniform random permutations `π : Equiv.Perm (Fin r)` the
  event `E_i(π) := ∀ a ∈ A i, ∀ b ∈ B i, π a < π b`, each `E_i` has probability
  `Nat.choose (|A i| + |B i|) |A i|⁻¹`, while for every `π`, the active indices
  `S(π) = {i | E_i(π)}` inject modulo `t + 1` after shifting into `[-t, t]`, giving `|S(π)| ≤ t + 1`.
-/

namespace OMA.MO229230Proof

lemma no_dvd_pos_lt {n : ℕ} {x : ℤ} (hpos : 0 < x) (hlt : x < n) : ¬ ((n : ℤ) ∣ x) := by
  rintro ⟨q, rfl⟩
  rcases le_or_gt q 0 with hq | hq
  · have : (n : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hq
    omega
  · have : (n : ℤ) ≤ (n : ℤ) * q := le_mul_of_one_le_right (by omega) (by omega)
    omega

lemma mod_eq_to_dvd {a b k n : ℕ} (h : b = (a + k) % n) :
    (n : ℤ) ∣ ((a : ℤ) + (k : ℤ) - (b : ℤ)) := by
  refine ⟨((a + k) / n : ℕ), ?_⟩
  have hdm := Nat.div_add_mod (a + k) n
  omega

lemma cyclic_diff_eq {a b k n : ℕ} (ha : a < n) (hk : k < n) (heq : b = (a + k) % n) :
    (b + n - a) % n = k := by
  rcases lt_or_ge (a + k) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at heq
    rw [heq, show a + k + n - a = k + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at heq
    rw [heq, show a + k - n + n - a = k by omega, Nat.mod_eq_of_lt hk]

lemma two_le_choose_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ≤ Nat.choose (a + b) a := by
  have hle : a + 1 ≤ a + b := by omega
  calc 2 ≤ a + 1 := by omega
    _ = Nat.choose (a + 1) a := by rw [Nat.choose_succ_self_right]
    _ ≤ Nat.choose (a + b) a := Nat.choose_le_choose a hle

lemma sum_le_of_le_2t_add_1 {r n t : ℕ} (ht : t + 1 ≤ n) (hn : n ≤ 2 * t + 1)
    (A B : Fin n → Finset (Fin r))
    (hAB : ∀ i j : Fin n, Disjoint (A i) (B j) ↔
      ∃ k : ℕ, k ≤ t ∧ j.1 = (i.1 + k) % n) :
    ∑ i : Fin n, ((Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)⁻¹) ≤
      (t + 1 : ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · calc ∑ i : Fin (t + 1), ((Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)⁻¹)
        ≤ ∑ _ : Fin (t + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hpos : (1 : ℝ) ≤ Nat.choose ((A i).card + (B i).card) (A i).card := by
            exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
          exact inv_le_one_of_one_le₀ hpos
      _ = (t + 1 : ℝ) := by simp
  · have hterm : ∀ i : Fin n,
        ((Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ := by
      intro i
      let j : Fin n := ⟨(i.1 + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩
      have hj_not : ¬ Disjoint (A i) (B j) := by
        rw [hAB]
        rintro ⟨k, hk, heq⟩
        have h1 : (n : ℤ) ∣ ((i.1 : ℤ) + (t + 1 : ℤ) - (j.1 : ℤ)) := mod_eq_to_dvd rfl
        have h2 : (n : ℤ) ∣ ((i.1 : ℤ) + (k : ℤ) - (j.1 : ℤ)) := mod_eq_to_dvd heq
        have hsub : (n : ℤ) ∣ ((t + 1 : ℤ) - (k : ℤ)) := by
          have := dvd_sub h1 h2
          rwa [show ((i.1 : ℤ) + (t + 1 : ℤ) - (j.1 : ℤ)) - ((i.1 : ℤ) + (k : ℤ) - (j.1 : ℤ)) =
            (t + 1 : ℤ) - (k : ℤ) by ring] at this
        exact no_dvd_pos_lt (by omega) (by omega) hsub
      obtain ⟨x, hxA, _⟩ := Finset.not_disjoint_iff.mp hj_not
      have ha : 1 ≤ (A i).card := Finset.card_pos.mpr ⟨x, hxA⟩
      let i' : Fin n := ⟨(i.1 + (n - (t + 1))) % n, Nat.mod_lt _ (by omega)⟩
      have hi_not : ¬ Disjoint (A i') (B i) := by
        rw [hAB]
        rintro ⟨k, hk, heq⟩
        have h1 : (n : ℤ) ∣ ((i.1 : ℤ) + ((n - (t + 1) : ℕ) : ℤ) - (i'.1 : ℤ)) :=
          mod_eq_to_dvd rfl
        have h2 : (n : ℤ) ∣ ((i'.1 : ℤ) + (k : ℤ) - (i.1 : ℤ)) := mod_eq_to_dvd heq
        have hadd : (n : ℤ) ∣ ((n : ℤ) - (t + 1 : ℤ) + (k : ℤ)) := by
          have := dvd_add h1 h2
          have hcast : ((n - (t + 1) : ℕ) : ℤ) = (n : ℤ) - (t + 1 : ℤ) := by omega
          rwa [hcast, show (i.1 : ℤ) + ((n : ℤ) - (t + 1 : ℤ)) - (i'.1 : ℤ) +
            ((i'.1 : ℤ) + (k : ℤ) - (i.1 : ℤ)) = (n : ℤ) - (t + 1 : ℤ) + (k : ℤ) by ring] at this
        have hsub : (n : ℤ) ∣ ((t + 1 : ℤ) - (k : ℤ)) := by
          have := dvd_sub (dvd_refl (n : ℤ)) hadd
          rwa [show (n : ℤ) - ((n : ℤ) - (t + 1 : ℤ) + (k : ℤ)) =
            (t + 1 : ℤ) - (k : ℤ) by ring] at this
        exact no_dvd_pos_lt (by omega) (by omega) hsub
      obtain ⟨y, _, hyB⟩ := Finset.not_disjoint_iff.mp hi_not
      have hb : 1 ≤ (B i).card := Finset.card_pos.mpr ⟨y, hyB⟩
      have hc : (2 : ℝ) ≤ Nat.choose ((A i).card + (B i).card) (A i).card := by
        exact_mod_cast two_le_choose_add ha hb
      exact inv_anti₀ (by norm_num) hc
    calc ∑ i : Fin n, ((Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)⁻¹)
        ≤ ∑ _ : Fin n, (2 : ℝ)⁻¹ := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (n : ℝ) * (2 : ℝ)⁻¹ := by simp
      _ ≤ (t + 1 : ℝ) := by
          have hnR : (n : ℝ) ≤ 2 * (t : ℝ) + 1 := by exact_mod_cast hn
          linarith

lemma card_perm_lt {r : ℕ} (A B : Finset (Fin r)) (hAB : Disjoint A B)
    (π : Equiv.Perm (Fin r)) :
    (Finset.univ.filter (fun σ : Equiv.Perm ↥(A ∪ B) =>
      ∀ (a : Fin r) (ha : a ∈ A) (b : Fin r) (hb : b ∈ B),
        π (σ ⟨a, Finset.mem_union_left B ha⟩).1 <
        π (σ ⟨b, Finset.mem_union_right A hb⟩).1)).card =
      A.card.factorial * B.card.factorial := by
  classical
  let U := A ∪ B
  have hUcard : U.card = A.card + B.card := Finset.card_union_of_disjoint hAB
  let S := U.image π
  have hScard : S.card = A.card + B.card := by
    rw [Finset.card_image_of_injective U π.injective, hUcard]
  let e : Fin (A.card + B.card) ≃o ↥S := S.orderIsoOfFin hScard
  let f : ↥U ≃ Fin (A.card + B.card) :=
    { toFun := fun u => e.symm ⟨π u.1, Finset.mem_image_of_mem π u.2⟩
      invFun := fun k => ⟨π.symm (e k).1, by
        have hk : (e k).1 ∈ S := (e k).2
        rw [Finset.mem_image] at hk
        obtain ⟨u, hu, heq⟩ := hk
        rw [← heq, π.symm_apply_apply]
        exact hu⟩
      left_inv := fun u => by simp
      right_inv := fun k => by simp }
  have hf_lt : ∀ u v : ↥U, π u.1 < π v.1 ↔ f u < f v := by
    intro u v
    have h1 : π u.1 ∈ S := Finset.mem_image_of_mem π u.2
    have h2 : π v.1 ∈ S := Finset.mem_image_of_mem π v.2
    change (⟨π u.1, h1⟩ : ↥S) < ⟨π v.1, h2⟩ ↔ e.symm ⟨π u.1, h1⟩ < e.symm ⟨π v.1, h2⟩
    exact e.symm.lt_iff_lt.symm
  let eU : ↥U ≃ ↥A ⊕ ↥B :=
    { toFun := fun u => if h : u.1 ∈ A then Sum.inl ⟨u.1, h⟩
        else Sum.inr ⟨u.1, (Finset.mem_union.mp u.2).resolve_left h⟩
      invFun := fun s => match s with
        | Sum.inl x => ⟨x.1, Finset.mem_union_left B x.2⟩
        | Sum.inr y => ⟨y.1, Finset.mem_union_right A y.2⟩
      left_inv := fun u => by by_cases h : u.1 ∈ A <;> simp [h]
      right_inv := fun s => by
        rcases s with x | y
        · simp [x.2]
        · have hyA : y.1 ∉ A := Finset.disjoint_right.mp hAB y.2
          simp [hyA] }
  have hA_lt_of : ∀ (σ : Equiv.Perm ↥U),
      (∀ (a : Fin r) (ha : a ∈ A) (b : Fin r) (hb : b ∈ B),
        π (σ ⟨a, Finset.mem_union_left B ha⟩).1 < π (σ ⟨b, Finset.mem_union_right A hb⟩).1) →
      ∀ x : ↥A, (f (σ ⟨x.1, Finset.mem_union_left B x.2⟩)).1 < A.card := by
    intro σ hσ x
    by_contra hxge
    have hxge' : A.card ≤ (f (σ ⟨x.1, Finset.mem_union_left B x.2⟩)).1 := by omega
    let k0 := f (σ ⟨x.1, Finset.mem_union_left B x.2⟩)
    have hsub : Finset.image (fun y : ↥B => f (σ ⟨y.1, Finset.mem_union_right A y.2⟩))
        Finset.univ ⊆ Finset.univ.filter (fun k : Fin (A.card + B.card) => k0 < k) := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨y, _, rfl⟩ := hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_lt _ _).mp (hσ x.1 x.2 y.1 y.2)⟩
    have hcardB : B.card ≤ (Finset.univ.filter (fun k : Fin (A.card + B.card) => k0 < k)).card := by
      calc B.card = Fintype.card ↥B := (Fintype.card_coe B).symm
        _ = (Finset.image (fun y : ↥B => f (σ ⟨y.1, Finset.mem_union_right A y.2⟩))
            Finset.univ).card := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro y₁ y₂ heq
            have hval : (⟨y₁.1, Finset.mem_union_right A y₁.2⟩ : ↥U) =
                ⟨y₂.1, Finset.mem_union_right A y₂.2⟩ := σ.injective (f.injective heq)
            exact Subtype.ext (by simpa using congr_arg Subtype.val hval)
        _ ≤ _ := Finset.card_le_card hsub
    have hcard_lt : (Finset.univ.filter (fun k : Fin (A.card + B.card) => k0 < k)).card =
        A.card + B.card - (k0.1 + 1) := by
      have hbi : (Finset.univ.filter (fun k : Fin (A.card + B.card) => k0 < k)) =
          Finset.image (fun m : Fin (A.card + B.card - (k0.1 + 1)) =>
            ⟨k0.1 + 1 + m.1, by omega⟩) Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        constructor
        · intro hk
          refine ⟨⟨k.1 - (k0.1 + 1), by omega⟩, ?_⟩
          change k0.1 + 1 + (k.1 - (k0.1 + 1)) = k.1
          exact Nat.add_sub_of_le hk
        · rintro ⟨m, hm⟩
          change k0.1 < k.1
          omega
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro m₁ m₂ hm
        exact Fin.ext (by have := congr_arg Fin.val hm; dsimp at this; omega)
    omega
  let hmap : ∀ (σ : Equiv.Perm ↥U),
      (∀ (a : Fin r) (ha : a ∈ A) (b : Fin r) (hb : b ∈ B),
        π (σ ⟨a, Finset.mem_union_left B ha⟩).1 < π (σ ⟨b, Finset.mem_union_right A hb⟩).1) →
      (↥A ≃ Fin A.card) × (↥B ≃ Fin B.card) := by
    intro σ hσ
    let g₁Fun : ↥A → Fin A.card := fun x =>
      ⟨(f (σ ⟨x.1, Finset.mem_union_left B x.2⟩)).1, hA_lt_of σ hσ x⟩
    have hg₁_inj : Function.Injective g₁Fun := by
      intro x₁ x₂ heq
      have heq1 : (g₁Fun x₁).1 = (g₁Fun x₂).1 := congr_arg Fin.val heq
      have heq' : f (σ ⟨x₁.1, Finset.mem_union_left B x₁.2⟩) =
          f (σ ⟨x₂.1, Finset.mem_union_left B x₂.2⟩) := Fin.ext heq1
      have hval : (⟨x₁.1, Finset.mem_union_left B x₁.2⟩ : ↥U) =
          ⟨x₂.1, Finset.mem_union_left B x₂.2⟩ := σ.injective (f.injective heq')
      exact Subtype.ext (by simpa using congr_arg Subtype.val hval)
    let g₁ : ↥A ≃ Fin A.card := Equiv.ofBijective g₁Fun
      ((Fintype.bijective_iff_injective_and_card g₁Fun).mpr ⟨hg₁_inj, by simp⟩)
    have hB_ge : ∀ y : ↥B, A.card ≤ (f (σ ⟨y.1, Finset.mem_union_right A y.2⟩)).1 := by
      intro y
      by_contra hylt
      have hylt' : (f (σ ⟨y.1, Finset.mem_union_right A y.2⟩)).1 < A.card := by omega
      obtain ⟨x, hx⟩ := g₁.surjective ⟨(f (σ ⟨y.1, Finset.mem_union_right A y.2⟩)).1, hylt'⟩
      have hx' : (g₁ x).1 = (f (σ ⟨y.1, Finset.mem_union_right A y.2⟩)).1 := congr_arg Fin.val hx
      have heq : f (σ ⟨x.1, Finset.mem_union_left B x.2⟩) =
          f (σ ⟨y.1, Finset.mem_union_right A y.2⟩) := Fin.ext hx'
      have hval : (⟨x.1, Finset.mem_union_left B x.2⟩ : ↥U) =
          ⟨y.1, Finset.mem_union_right A y.2⟩ := σ.injective (f.injective heq)
      have hxy : x.1 = y.1 := congr_arg Subtype.val hval
      exact Finset.disjoint_left.mp hAB x.2 (hxy ▸ y.2)
    let g₂Fun : ↥B → Fin B.card := fun y =>
      ⟨(f (σ ⟨y.1, Finset.mem_union_right A y.2⟩)).1 - A.card, by
        have hge := hB_ge y
        have hlt := (f (σ ⟨y.1, Finset.mem_union_right A y.2⟩)).2
        omega⟩
    have hg₂_inj : Function.Injective g₂Fun := by
      intro y₁ y₂ heq
      have h1 := hB_ge y₁
      have h2 := hB_ge y₂
      have heqv : (f (σ ⟨y₁.1, Finset.mem_union_right A y₁.2⟩)).1 =
          (f (σ ⟨y₂.1, Finset.mem_union_right A y₂.2⟩)).1 := by
        have := congr_arg Fin.val heq
        dsimp [g₂Fun] at this
        omega
      have hval : (⟨y₁.1, Finset.mem_union_right A y₁.2⟩ : ↥U) =
          ⟨y₂.1, Finset.mem_union_right A y₂.2⟩ := σ.injective (f.injective (Fin.ext heqv))
      exact Subtype.ext (by simpa using congr_arg Subtype.val hval)
    let g₂ : ↥B ≃ Fin B.card := Equiv.ofBijective g₂Fun
      ((Fintype.bijective_iff_injective_and_card g₂Fun).mpr ⟨hg₂_inj, by simp⟩)
    exact (g₁, g₂)
  have hcard_bij : (Finset.univ.filter (fun σ : Equiv.Perm ↥U =>
      ∀ (a : Fin r) (ha : a ∈ A) (b : Fin r) (hb : b ∈ B),
        π (σ ⟨a, Finset.mem_union_left B ha⟩).1 <
        π (σ ⟨b, Finset.mem_union_right A hb⟩).1)).card =
      (Finset.univ : Finset ((↥A ≃ Fin A.card) × (↥B ≃ Fin B.card))).card := by
    refine Finset.card_bij (fun σ hσ => hmap σ (Finset.mem_filter.mp hσ).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have hp₁ := (Finset.mem_filter.mp hσ₁).2
      have hp₂ := (Finset.mem_filter.mp hσ₂).2
      have hfst : (hmap σ₁ hp₁).1 = (hmap σ₂ hp₂).1 := congr_arg Prod.fst heq
      have hsnd : (hmap σ₁ hp₁).2 = (hmap σ₂ hp₂).2 := congr_arg Prod.snd heq
      apply Equiv.ext
      intro u
      by_cases huA : u.1 ∈ A
      · have h1 := congr_arg (fun e : ↥A ≃ Fin A.card => (e ⟨u.1, huA⟩).1) hfst
        have hfeq : f (σ₁ u) = f (σ₂ u) := Fin.ext h1
        exact f.injective hfeq
      · have huB : u.1 ∈ B := (Finset.mem_union.mp u.2).resolve_left huA
        have h2 := congr_arg (fun e : ↥B ≃ Fin B.card => (e ⟨u.1, huB⟩).1) hsnd
        dsimp [hmap] at h2
        have h1₁ := hA_lt_of σ₁ hp₁
        have h1₂ := hA_lt_of σ₂ hp₂
        have hge₁ : A.card ≤ (f (σ₁ u)).1 := by
          by_contra hlt
          have hlt' : (f (σ₁ u)).1 < A.card := by omega
          have hsur := ((Fintype.bijective_iff_injective_and_card (hmap σ₁ hp₁).1.toFun).mpr
            ⟨(hmap σ₁ hp₁).1.injective, by simp⟩).2
          obtain ⟨x, hx⟩ := hsur ⟨(f (σ₁ u)).1, hlt'⟩
          have hx' : ((hmap σ₁ hp₁).1 x).1 = (f (σ₁ u)).1 := congr_arg Fin.val hx
          have heqf : f (σ₁ ⟨x.1, Finset.mem_union_left B x.2⟩) = f (σ₁ u) := Fin.ext hx'
          have hxu : x.1 = u.1 := congr_arg Subtype.val (σ₁.injective (f.injective heqf))
          exact huA (hxu ▸ x.2)
        have hge₂ : A.card ≤ (f (σ₂ u)).1 := by
          by_contra hlt
          have hlt' : (f (σ₂ u)).1 < A.card := by omega
          have hsur := ((Fintype.bijective_iff_injective_and_card (hmap σ₂ hp₂).1.toFun).mpr
            ⟨(hmap σ₂ hp₂).1.injective, by simp⟩).2
          obtain ⟨x, hx⟩ := hsur ⟨(f (σ₂ u)).1, hlt'⟩
          have hx' : ((hmap σ₂ hp₂).1 x).1 = (f (σ₂ u)).1 := congr_arg Fin.val hx
          have heqf : f (σ₂ ⟨x.1, Finset.mem_union_left B x.2⟩) = f (σ₂ u) := Fin.ext hx'
          have hxu : x.1 = u.1 := congr_arg Subtype.val (σ₂.injective (f.injective heqf))
          exact huA (hxu ▸ x.2)
        have hfeq : f (σ₁ u) = f (σ₂ u) := Fin.ext (by omega)
        exact f.injective hfeq
    · rintro ⟨g₁, g₂⟩ _
      let g : ↥U ≃ Fin (A.card + B.card) :=
        eU.trans ((Equiv.sumCongr g₁ g₂).trans finSumFinEquiv)
      let σ : Equiv.Perm ↥U := g.trans f.symm
      have hσ : ∀ (a : Fin r) (ha : a ∈ A) (b : Fin r) (hb : b ∈ B),
          π (σ ⟨a, Finset.mem_union_left B ha⟩).1 <
          π (σ ⟨b, Finset.mem_union_right A hb⟩).1 := by
        intro a ha b hb
        rw [hf_lt]
        have haA : (⟨a, Finset.mem_union_left B ha⟩ : ↥U).1 ∈ A := ha
        have hbA : (⟨b, Finset.mem_union_right A hb⟩ : ↥U).1 ∉ A :=
          Finset.disjoint_right.mp hAB hb
        simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, g, eU, Equiv.coe_fn_mk,
          dif_pos haA, dif_neg hbA, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        change (g₁ ⟨a, ha⟩).1 < A.card + (g₂ ⟨b, hb⟩).1
        omega
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, ?_⟩
      ext x
      · simp only [hmap, Equiv.ofBijective_apply, σ, g, eU, Equiv.trans_apply,
          Equiv.apply_symm_apply, Equiv.coe_fn_mk, dif_pos x.2, Equiv.sumCongr_apply, Sum.map_inl,
          finSumFinEquiv_apply_left, Fin.val_castAdd]
      · have hxA : x.1 ∉ A := Finset.disjoint_right.mp hAB x.2
        simp only [hmap, Equiv.ofBijective_apply, σ, g, eU, Equiv.trans_apply,
          Equiv.apply_symm_apply, Equiv.coe_fn_mk, dif_neg hxA, Equiv.sumCongr_apply, Sum.map_inr,
          finSumFinEquiv_apply_right, Fin.val_natAdd, Subtype.coe_eta]
        omega
  rw [hcard_bij, Finset.card_univ, Fintype.card_prod]
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥A = A.card)) (Equiv.refl (Fin A.card)))]
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥B = B.card)) (Equiv.refl (Fin B.card)))]
  simp [Fintype.card_perm]

lemma perm_count {r : ℕ} (A B : Finset (Fin r)) (hAB : Disjoint A B) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin r) =>
      ∀ a ∈ A, ∀ b ∈ B, π a < π b)).card * Nat.choose (A.card + B.card) A.card =
      r.factorial := by
  classical
  let U := A ∪ B
  have hUcard : U.card = A.card + B.card := Finset.card_union_of_disjoint hAB
  let P : Equiv.Perm (Fin r) → Prop := fun π => ∀ a ∈ A, ∀ b ∈ B, π a < π b
  let S_all : Finset (Equiv.Perm (Fin r) × Equiv.Perm ↥U) :=
    Finset.univ.filter (fun p => P (p.1 * Equiv.Perm.ofSubtype p.2))
  have hcount1 : S_all.card = (Finset.univ.filter P).card * (A.card + B.card).factorial := by
    have hcard_each : ∀ σ : Equiv.Perm ↥U,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin r) =>
          P (π * Equiv.Perm.ofSubtype σ))).card = (Finset.univ.filter P).card := by
      intro σ
      refine Finset.card_bij (fun π _ => π * Equiv.Perm.ofSubtype σ) ?_ ?_ ?_
      · intro π hπ
        simpa using hπ
      · intro π₁ _ π₂ _ h
        exact mul_right_cancel h
      · intro π hπ
        refine ⟨π * (Equiv.Perm.ofSubtype σ)⁻¹, ?_, by simp⟩
        simpa using hπ
    have hsigma : S_all.card = ∑ σ : Equiv.Perm ↥U,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin r) =>
          P (π * Equiv.Perm.ofSubtype σ))).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      simp [Finset.card_filter]
    rw [hsigma]
    simp_rw [hcard_each]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hUcard,
      smul_eq_mul, mul_comm]
  have hcount2 : S_all.card = r.factorial * (A.card.factorial * B.card.factorial) := by
    have hcard_each : ∀ π : Equiv.Perm (Fin r),
        (Finset.univ.filter (fun σ : Equiv.Perm ↥U =>
          P (π * Equiv.Perm.ofSubtype σ))).card = A.card.factorial * B.card.factorial := by
      intro π
      have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm ↥U =>
          P (π * Equiv.Perm.ofSubtype σ))) =
          Finset.univ.filter (fun σ : Equiv.Perm ↥U =>
            ∀ (a : Fin r) (ha : a ∈ A) (b : Fin r) (hb : b ∈ B),
              π (σ ⟨a, Finset.mem_union_left B ha⟩).1 <
              π (σ ⟨b, Finset.mem_union_right A hb⟩).1) := by
        refine Finset.filter_congr (fun σ _ => ?_)
        refine forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
        simp [Equiv.Perm.mul_apply,
          Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_union_left B ha),
          Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_union_right A hb)]
      rw [hfilt]
      exact card_perm_lt A B hAB π
    have hpi : S_all.card = ∑ π : Equiv.Perm (Fin r),
        (Finset.univ.filter (fun σ : Equiv.Perm ↥U =>
          P (π * Equiv.Perm.ofSubtype σ))).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp [Finset.card_filter]
    rw [hpi]
    simp_rw [hcard_each]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have hmul : (Finset.univ.filter P).card * (A.card + B.card).factorial =
      r.factorial * (A.card.factorial * B.card.factorial) := hcount1.symm.trans hcount2
  have hchoose : Nat.choose (A.card + B.card) A.card * (A.card.factorial * B.card.factorial) =
      (A.card + B.card).factorial := by
    have hcm := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right A.card B.card)
    rw [Nat.add_sub_cancel_left] at hcm
    linarith
  have hpos : 0 < A.card.factorial * B.card.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (Finset.univ.filter P).card * Nat.choose (A.card + B.card) A.card *
        (A.card.factorial * B.card.factorial)
      = (Finset.univ.filter P).card *
        (Nat.choose (A.card + B.card) A.card * (A.card.factorial * B.card.factorial)) := by ring
    _ = (Finset.univ.filter P).card * (A.card + B.card).factorial := by rw [hchoose]
    _ = r.factorial * (A.card.factorial * B.card.factorial) := hmul

lemma active_card_le {r n t : ℕ} (hn : 2 * t + 2 ≤ n)
    (A B : Fin n → Finset (Fin r))
    (hAB : ∀ i j : Fin n, Disjoint (A i) (B j) ↔
      ∃ k : ℕ, k ≤ t ∧ j.1 = (i.1 + k) % n)
    (π : Equiv.Perm (Fin r)) :
    (Finset.univ.filter (fun i : Fin n => ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)).card ≤ t + 1 := by
  let S := Finset.univ.filter (fun i : Fin n => ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)
  change S.card ≤ t + 1
  rcases S.eq_empty_or_nonempty with hS | ⟨i₀, hi₀⟩
  · simp [hS]
  have hcompat : ∀ i j : Fin n, i ∈ S → j ∈ S →
      (∃ k ≤ t, j.1 = (i.1 + k) % n) ∨ (∃ k ≤ t, i.1 = (j.1 + k) % n) := by
    intro i j hi hj
    by_contra hneither
    have h1 : ¬ Disjoint (A i) (B j) := by
      rw [hAB]
      rintro ⟨k, hk, heq⟩
      exact hneither (Or.inl ⟨k, hk, heq⟩)
    have h2 : ¬ Disjoint (A j) (B i) := by
      rw [hAB]
      rintro ⟨k, hk, heq⟩
      exact hneither (Or.inr ⟨k, hk, heq⟩)
    obtain ⟨x, hxAi, hxBj⟩ := Finset.not_disjoint_iff.mp h1
    obtain ⟨y, hyAj, hyBi⟩ := Finset.not_disjoint_iff.mp h2
    have hpi_i := (Finset.mem_filter.mp hi).2 x hxAi y hyBi
    have hpi_j := (Finset.mem_filter.mp hj).2 y hyAj x hxBj
    omega
  let d : Fin n → ℤ := fun i =>
    if (i.1 + n - i₀.1) % n ≤ t then Int.ofNat ((i.1 + n - i₀.1) % n)
    else -Int.ofNat ((i₀.1 + n - i.1) % n)
  have hd_prop : ∀ i ∈ S,
      -(t : ℤ) ≤ d i ∧ d i ≤ t ∧ (n : ℤ) ∣ ((i.1 : ℤ) - (i₀.1 : ℤ) - d i) := by
    intro i hi
    rcases hcompat i₀ i hi₀ hi with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
    · have hmod : (i.1 + n - i₀.1) % n = k := cyclic_diff_eq i₀.2 (by omega) heq
      have hd_eq : d i = (k : ℤ) := by
        dsimp [d]
        rw [if_pos (by omega)]
        exact_mod_cast hmod
      rw [hd_eq]
      refine ⟨by omega, by omega, ?_⟩
      have hdv := mod_eq_to_dvd heq
      rw [show (i.1 : ℤ) - (i₀.1 : ℤ) - (k : ℤ) = -((i₀.1 : ℤ) + (k : ℤ) - (i.1 : ℤ)) by ring]
      exact dvd_neg.mpr hdv
    · have hmod2 : (i₀.1 + n - i.1) % n = k := cyclic_diff_eq i.2 (by omega) heq
      rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hkpos
      · subst hk0
        have hi_eq : i.1 = i₀.1 := by simpa [Nat.mod_eq_of_lt i.2] using heq.symm
        have hd_eq : d i = 0 := by simp [d, hi_eq]
        rw [hd_eq]
        refine ⟨by omega, by omega, ?_⟩
        simp [hi_eq]
      · have hnotle : ¬ (i.1 + n - i₀.1) % n ≤ t := by
          intro hle
          have h1 : (n : ℤ) ∣ ((i.1 : ℤ) + (n : ℤ) - (i₀.1 : ℤ) -
              ((i.1 + n - i₀.1) % n : ℕ)) := by
            have := mod_eq_to_dvd (a := i.1 + n - i₀.1) (k := 0) (n := n) (b := (i.1 + n - i₀.1) % n) rfl
            have hcast : ((i.1 + n - i₀.1 : ℕ) : ℤ) = (i.1 : ℤ) + (n : ℤ) - (i₀.1 : ℤ) := by omega
            simpa [hcast] using this
          have h2 : (n : ℤ) ∣ ((i.1 : ℤ) + (k : ℤ) - (i₀.1 : ℤ)) := mod_eq_to_dvd heq
          have hsub : (n : ℤ) ∣ (n : ℤ) - ((((i.1 + n - i₀.1) % n : ℕ) : ℤ) + (k : ℤ)) := by
            have := dvd_neg.mpr (dvd_sub h2 h1)
            rwa [show -(((i.1 : ℤ) + (k : ℤ) - (i₀.1 : ℤ)) -
              ((i.1 : ℤ) + (n : ℤ) - (i₀.1 : ℤ) - (((i.1 + n - i₀.1) % n : ℕ) : ℤ))) =
              (n : ℤ) - ((((i.1 + n - i₀.1) % n : ℕ) : ℤ) + (k : ℤ)) by ring] at this
          exact no_dvd_pos_lt (by omega) (by omega) hsub
        have hd_eq : d i = -(k : ℤ) := by
          dsimp [d]
          rw [if_neg hnotle]
          exact_mod_cast congr_arg (fun m : ℕ => -(m : ℤ)) hmod2
        rw [hd_eq]
        refine ⟨by omega, by omega, ?_⟩
        simpa [sub_neg_eq_add, show (i.1 : ℤ) - (i₀.1 : ℤ) + (k : ℤ) =
          (i.1 : ℤ) + (k : ℤ) - (i₀.1 : ℤ) by ring] using mod_eq_to_dvd heq
  let φ : Fin n → Fin (t + 1) := fun i =>
    ⟨((d i) % (t + 1 : ℤ)).toNat, by
      have hpos : (0 : ℤ) ≤ (d i) % (t + 1 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : (d i) % (t + 1 : ℤ) < t + 1 := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  have hinj : Set.InjOn φ (S : Set (Fin n)) := by
    intro i hi j hj hφ
    have hiP := hd_prop i hi
    have hjP := hd_prop j hj
    have heq_mod : (d i) % (t + 1 : ℤ) = (d j) % (t + 1 : ℤ) := by
      have h1 : (0 : ℤ) ≤ (d i) % (t + 1 : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : (0 : ℤ) ≤ (d j) % (t + 1 : ℤ) := Int.emod_nonneg _ (by omega)
      have := congr_arg Fin.val hφ
      dsimp [φ] at this
      omega
    have hdvd : (t + 1 : ℤ) ∣ (d i - d j) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod, heq_mod, sub_self, Int.zero_emod]
    obtain ⟨m, hm⟩ := hdvd
    have hm_bound : m = 0 ∨ m = 1 ∨ m = -1 := by
      have hdiff : -(2 * (t : ℤ)) ≤ d i - d j ∧ d i - d j ≤ 2 * (t : ℤ) := by omega
      rw [hm] at hdiff
      rcases le_or_gt m (-2) with hm2 | hm2
      · nlinarith
      rcases le_or_gt 2 m with hm2' | hm2'
      · nlinarith
      omega
    rcases hm_bound with rfl | rfl | rfl
    · have hd_eq : d i = d j := by linarith
      have hsub : (n : ℤ) ∣ ((i.1 : ℤ) - (j.1 : ℤ)) := by
        have := dvd_sub hiP.2.2 hjP.2.2
        rwa [show ((i.1 : ℤ) - (i₀.1 : ℤ) - d i) - ((j.1 : ℤ) - (i₀.1 : ℤ) - d j) =
          (i.1 : ℤ) - (j.1 : ℤ) by rw [hd_eq]; ring] at this
      obtain ⟨q, hq⟩ := hsub
      have hq0 : q = 0 := by
        have hi' : (i.1 : ℤ) < n := by exact_mod_cast i.2
        have hj' : (j.1 : ℤ) < n := by exact_mod_cast j.2
        nlinarith
      subst hq0
      exact Fin.ext (by omega)
    · exfalso
      have hd_diff : d i - d j = (t + 1 : ℤ) := by linarith
      have hij_mod : (n : ℤ) ∣ ((i.1 : ℤ) - (j.1 : ℤ) - (t + 1 : ℤ)) := by
        have := dvd_sub hiP.2.2 hjP.2.2
        rwa [show ((i.1 : ℤ) - (i₀.1 : ℤ) - d i) - ((j.1 : ℤ) - (i₀.1 : ℤ) - d j) =
          (i.1 : ℤ) - (j.1 : ℤ) - (t + 1 : ℤ) by linarith] at this
      rcases hcompat i j hi hj with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
      · have hk' : (n : ℤ) ∣ ((i.1 : ℤ) + (k : ℤ) - (j.1 : ℤ)) := mod_eq_to_dvd heq
        have hdvd_pos : (n : ℤ) ∣ ((t + 1 : ℤ) + (k : ℤ)) := by
          have := dvd_sub hk' hij_mod
          rwa [show ((i.1 : ℤ) + (k : ℤ) - (j.1 : ℤ)) - ((i.1 : ℤ) - (j.1 : ℤ) - (t + 1 : ℤ)) =
            (t + 1 : ℤ) + (k : ℤ) by ring] at this
        exact no_dvd_pos_lt (by omega) (by omega) hdvd_pos
      · have hk' : (n : ℤ) ∣ ((j.1 : ℤ) + (k : ℤ) - (i.1 : ℤ)) := mod_eq_to_dvd heq
        have hdvd_pos : (n : ℤ) ∣ ((t + 1 : ℤ) - (k : ℤ)) := by
          have := dvd_neg.mpr (dvd_add hij_mod hk')
          rwa [show -(((i.1 : ℤ) - (j.1 : ℤ) - (t + 1 : ℤ)) + ((j.1 : ℤ) + (k : ℤ) - (i.1 : ℤ))) =
            (t + 1 : ℤ) - (k : ℤ) by ring] at this
        exact no_dvd_pos_lt (by omega) (by omega) hdvd_pos
    · exfalso
      have hd_diff : d j - d i = (t + 1 : ℤ) := by linarith
      have hji_mod : (n : ℤ) ∣ ((j.1 : ℤ) - (i.1 : ℤ) - (t + 1 : ℤ)) := by
        have := dvd_sub hjP.2.2 hiP.2.2
        rwa [show ((j.1 : ℤ) - (i₀.1 : ℤ) - d j) - ((i.1 : ℤ) - (i₀.1 : ℤ) - d i) =
          (j.1 : ℤ) - (i.1 : ℤ) - (t + 1 : ℤ) by linarith] at this
      rcases hcompat j i hj hi with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
      · have hk' : (n : ℤ) ∣ ((j.1 : ℤ) + (k : ℤ) - (i.1 : ℤ)) := mod_eq_to_dvd heq
        have hdvd_pos : (n : ℤ) ∣ ((t + 1 : ℤ) + (k : ℤ)) := by
          have := dvd_sub hk' hji_mod
          rwa [show ((j.1 : ℤ) + (k : ℤ) - (i.1 : ℤ)) - ((j.1 : ℤ) - (i.1 : ℤ) - (t + 1 : ℤ)) =
            (t + 1 : ℤ) + (k : ℤ) by ring] at this
        exact no_dvd_pos_lt (by omega) (by omega) hdvd_pos
      · have hk' : (n : ℤ) ∣ ((i.1 : ℤ) + (k : ℤ) - (j.1 : ℤ)) := mod_eq_to_dvd heq
        have hdvd_pos : (n : ℤ) ∣ ((t + 1 : ℤ) - (k : ℤ)) := by
          have := dvd_neg.mpr (dvd_add hji_mod hk')
          rwa [show -(((j.1 : ℤ) - (i.1 : ℤ) - (t + 1 : ℤ)) + ((i.1 : ℤ) + (k : ℤ) - (j.1 : ℤ))) =
            (t + 1 : ℤ) - (k : ℤ) by ring] at this
        exact no_dvd_pos_lt (by omega) (by omega) hdvd_pos
  have := Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
  simpa using this

end OMA.MO229230Proof

theorem OMA.solution : type_of% @OMA.S_mo_229230.main := by
  intro r n t ht A B hAB
  rcases le_or_gt n (2 * t + 1) with hn | hn
  · exact OMA.MO229230Proof.sum_le_of_le_2t_add_1 ht hn A B hAB
  · have hprob : ∀ i : Fin n,
        ((Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)⁻¹) =
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) =>
            ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)).card : ℝ) / (r.factorial : ℝ) := by
      intro i
      have hdisj : Disjoint (A i) (B i) := by
        rw [hAB]
        exact ⟨0, Nat.zero_le t, by simp [Nat.mod_eq_of_lt i.2]⟩
      have hcnt : ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) =>
          ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)).card : ℝ) *
          (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ) = (r.factorial : ℝ) := by
        exact_mod_cast OMA.MO229230Proof.perm_count (A i) (B i) hdisj
      have hrf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
      have hch : (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
      field_simp [hrf, hch]
      linarith
    simp_rw [hprob]
    rw [← Finset.sum_div]
    have hswap : ∑ i : Fin n,
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin r) =>
          ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)).card : ℝ) =
        ∑ π : Equiv.Perm (Fin r),
        ((Finset.univ.filter (fun i : Fin n =>
          ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)).card : ℝ) := by
      exact_mod_cast (by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm :
          ∑ i : Fin n, (Finset.univ.filter (fun π : Equiv.Perm (Fin r) =>
            ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)).card =
          ∑ π : Equiv.Perm (Fin r), (Finset.univ.filter (fun i : Fin n =>
            ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)).card)
    rw [hswap]
    have hrf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    rw [div_le_iff₀ hrf]
    calc ∑ π : Equiv.Perm (Fin r),
          ((Finset.univ.filter (fun i : Fin n =>
            ∀ a ∈ A i, ∀ b ∈ B i, π a < π b)).card : ℝ)
        ≤ ∑ _ : Equiv.Perm (Fin r), (t + 1 : ℝ) := by
          refine Finset.sum_le_sum (fun π _ => ?_)
          exact_mod_cast OMA.MO229230Proof.active_card_le hn A B hAB π
      _ = (t + 1 : ℝ) * (r.factorial : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          ring
