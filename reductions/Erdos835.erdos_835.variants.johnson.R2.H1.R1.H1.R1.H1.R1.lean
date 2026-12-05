import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1

/-!
An ordinary proper coloring on the ground set with one point deleted
suffices. The odd complete-graph argument restores the deleted point.
The two restored colors give the sides directly with a constant label.
-/

open Finset Relation

namespace OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1_H1_R1

/-- Proper coloring on the middle layer of the ground set with one point removed. -/
def H1 : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 17 ≤ p ∧
    ∃ (y : Fin (2 * p - 3)) (d : Finset (Fin (2 * p - 3)) → Fin p),
      ∀ S : Finset (Fin (2 * p - 3)), S.card = p - 3 → y ∉ S →
        ∀ a ∉ S, ∀ t ∉ S, a ≠ y → t ≠ y → a ≠ t →
          d (insert a S) ≠ d (insert t S)

/-- Binomial lower bound ensuring the component label type is inhabited. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ^ k ≤ (2 * k + 1).choose k

lemma label_exists : H2 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    calc
      2 ^ k * 2 ≤ (2 * k + 1).choose k * 2 := Nat.mul_le_mul_right 2 ih
      _ = (2 * k + 2).choose (k + 1) := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ',
          Nat.choose_symm_half, Nat.mul_two]
      _ ≤ (2 * (k + 1) + 1).choose (k + 1) :=
        Nat.choose_le_choose _ (by omega)

-- The following parity argument is from the merged proof in PR 10162.
private theorem even_of_involution {A : Type*} [Fintype A] [LinearOrder A]
    (τ : A → A) (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a) :
    Even (Fintype.card A) := by
  let L := univ.filter fun a : A => a < τ a
  let R := univ.filter fun a : A => τ a < a
  have hLR : L.card ≤ R.card := by
    refine card_le_card_of_injOn τ ?_ hτ.injective.injOn
    intro a ha
    have h := (mem_filter.mp (show a ∈ L from ha)).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [hτ]; exact h⟩
  have hRL : R.card ≤ L.card := by
    refine card_le_card_of_injOn τ ?_ hτ.injective.injOn
    intro a ha
    have h := (mem_filter.mp (show a ∈ R from ha)).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [hτ]; exact h⟩
  have hother : univ.filter (fun a : A => ¬ a < τ a) = R := by
    ext a
    simp only [R, mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hne a), le_of_lt⟩
  have hsum := (univ : Finset A).card_filter_add_card_filter_not (fun a => a < τ a)
  change L.card + (univ.filter fun a : A => ¬ a < τ a).card = (univ : Finset A).card at hsum
  rw [hother, card_univ] at hsum
  exact ⟨L.card, by omega⟩

private theorem omitted_injective (p : ℕ) (hp : Odd p) (Q : Finset (Fin (2*p-3))) (hQ : Q.card = p)
    (e : Fin (2*p-3) → Fin (2*p-3) → Fin p)
    (hsym : ∀ a ∈ Q, ∀ b ∈ Q, e a b = e b a)
    (hlocal : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, b ≠ a → c ≠ a → b ≠ c → e a b ≠ e a c)
    (f : Fin (2*p-3) → Fin p)
    (hmiss : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → e a b ≠ f a) : Set.InjOn f Q := by
  classical
  have himage (a : Fin (2*p-3)) (ha : a ∈ Q) :
      (Q.erase a).image (e a) = (univ : Finset (Fin p)).erase (f a) := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
      obtain ⟨hba, hbQ⟩ := mem_erase.mp hb
      exact mem_erase.mpr ⟨hmiss a ha b hbQ hba.symm, mem_univ _⟩
    · have hi : Set.InjOn (e a) ((Q.erase a : Finset (Fin (2*p-3))) : Set _) := by
        intro b hb c hc hbc
        obtain ⟨hba, hbQ⟩ := mem_erase.mp (show b ∈ Q.erase a from hb)
        obtain ⟨hca, hcQ⟩ := mem_erase.mp (show c ∈ Q.erase a from hc)
        by_contra! hne
        exact hlocal a ha b hbQ c hcQ hba hca hne hbc
      rw [card_image_of_injOn hi, card_erase_of_mem ha, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, hQ]
  let F : Q → Fin p := fun a => f a
  have hs : Function.Surjective F := by
    intro c
    by_contra! hnone
    have hchoose (a : Q) : ∃ b : Q, b ≠ a ∧ e a b = c := by
      have hc : c ∈ (Q.erase (a : Fin (2*p-3))).image (e a) := by
        rw [himage a a.property]
        exact mem_erase.mpr ⟨(hnone a).symm, mem_univ _⟩
      obtain ⟨b, hb, he⟩ := mem_image.mp hc
      obtain ⟨hba, hbQ⟩ := mem_erase.mp hb
      exact ⟨⟨b, hbQ⟩, fun heq => hba (congrArg Subtype.val heq), he⟩
    choose τ hne hcolor using hchoose
    have hinv : Function.Involutive τ := by
      intro a
      apply Subtype.ext
      by_contra! hne'
      have ht₁ : (τ (τ a)).val ≠ (τ a).val := fun h => hne (τ a) (Subtype.ext h)
      have ht₂ : a.val ≠ (τ a).val := fun h => hne a (Subtype.ext h.symm)
      exact hlocal (τ a) (τ a).property (τ (τ a)) (τ (τ a)).property a a.property ht₁ ht₂ hne'
        ((hcolor (τ a)).trans ((hsym (τ a) (τ a).property a a.property).trans (hcolor a)).symm)
    have heven := even_of_involution τ hinv hne
    rw [Fintype.card_coe, hQ] at heven
    exact (Nat.not_even_iff_odd.mpr hp) heven
  have hcards : Fintype.card Q = Fintype.card (Fin p) := by rw [Fintype.card_coe, hQ, Fintype.card_fin]
  have hinj := ((Fintype.bijective_iff_surjective_and_card F).mpr ⟨hs, hcards⟩).1
  intro a ha b hb h
  exact congrArg Subtype.val (hinj (show F ⟨a, ha⟩ = F ⟨b, hb⟩ from h))


private lemma injective_star {p : ℕ} (hp : 17 ≤ p)
    (d : Finset (Fin (2 * p - 3)) → Fin p)
    (hd : ∀ S : Finset (Fin (2 * p - 3)), S.card = p - 3 →
      ∀ c : Fin p, ∃ a ∉ S, d (insert a S) = c)
    (S : Finset (Fin (2 * p - 3))) (hS : S.card = p - 3) :
    Set.InjOn (fun a => d (insert a S)) (↑Sᶜ : Set (Fin (2 * p - 3))) := by
  classical
  let f : (Sᶜ : Finset (Fin (2 * p - 3))) → Fin p := fun a => d (insert a.val S)
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨a, ha, hc⟩ := hd S hS c
    exact ⟨⟨a, mem_compl.mpr ha⟩, hc⟩
  have hcard : Fintype.card (Sᶜ : Finset (Fin (2 * p - 3))) = Fintype.card (Fin p) := by
    rw [Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_fin, hS]
    omega
  have hinj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩).1
  intro a ha t ht h
  exact congrArg Subtype.val (hinj (show f ⟨a, ha⟩ = f ⟨t, ht⟩ from h))

private lemma insert_of_subset_card {α : Type*} [DecidableEq α]
    {U A : Finset α} (hUA : U ⊆ A) (hc : A.card = U.card + 1) :
    ∃ a ∈ A, a ∉ U ∧ insert a U = A := by
  have hnon : (A \ U).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset hUA, hc]
    omega
  obtain ⟨a, ha⟩ := hnon
  obtain ⟨haA, haU⟩ := mem_sdiff.mp ha
  refine ⟨a, haA, haU, eq_of_subset_of_card_le (insert_subset haA hUA) ?_⟩
  rw [card_insert_of_notMem haU, hc]

private lemma distinct_of_intersection {p : ℕ} (hp : 17 ≤ p)
    (d : Finset (Fin (2 * p - 3)) → Fin p)
    (hd : ∀ S : Finset (Fin (2 * p - 3)), S.card = p - 3 →
      ∀ c : Fin p, ∃ a ∉ S, d (insert a S) = c)
    (A B : Finset (Fin (2 * p - 3))) (ha : A.card = p - 2) (hb : B.card = p - 2)
    (hi : (A ∩ B).card = p - 3) : d A ≠ d B := by
  obtain ⟨a, haA, haI, hea⟩ := insert_of_subset_card inter_subset_left
    (show A.card = (A ∩ B).card + 1 by omega)
  obtain ⟨t, htB, htI, het⟩ := insert_of_subset_card inter_subset_right
    (show B.card = (A ∩ B).card + 1 by omega)
  have hat : a ≠ t := fun he => haI (mem_inter.mpr ⟨haA, he.symm ▸ htB⟩)
  intro h
  exact hat (injective_star hp d hd (A ∩ B) hi
    (mem_compl.mpr haI) (mem_compl.mpr htI) (by
      change d (insert a (A ∩ B)) = d (insert t (A ∩ B))
      rwa [hea, het]))

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨p, pp, hp, y, d, hd⟩ hbudget
  obtain ⟨full, hfull⟩ :=
    OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1.restore_last
      hp (pp.odd_of_ne_two (by omega)) omitted_injective y d hd
  let x : Fin (2 * p - 3) :=
    if y.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hxy : x ≠ y := by
    intro h
    have hv := congrArg Fin.val h
    by_cases h0 : y.val = 0 <;> simp [x, h0] at hv
    omega
  let b (S : Finset (Fin (2 * p - 3))) (c : Fin p) := decide (full (insert y S) = c)
  have hpos : 0 < 2 * (2 * p - 5).choose (p - 3) / 2 ^ (p - 3) := by
    refine Nat.div_pos_iff.mpr ⟨by positivity, ?_⟩
    rw [show 2 * p - 5 = 2 * (p - 3) + 1 by omega]
    have h := hbudget (p - 3)
    omega
  let q₀ : Fin (2 * (2 * p - 5).choose (p - 3) / 2 ^ (p - 3)) := ⟨0, hpos⟩
  let V (S : Finset (Fin (2 * p - 3))) := S.card = p - 3 ∧ x ∉ S ∧ y ∉ S
  let M (S : Finset (Fin (2 * p - 3))) (c : Fin p) :=
    ∀ a ∉ S, a ≠ x → a ≠ y → full (insert a S) ≠ c
  have hx_or_y {S : Finset (Fin (2 * p - 3))} {c : Fin p} (hs : V S) (hm : M S c) :
      full (insert x S) = c ∨ full (insert y S) = c := by
    obtain ⟨a, ha, hc⟩ := hfull S hs.1 c
    by_cases hax : a = x
    · exact Or.inl (hax ▸ hc)
    · by_cases hay : a = y
      · exact Or.inr (hay ▸ hc)
      · exact (hm a ha hax hay hc).elim
  have unique_label {S : Finset (Fin (2 * p - 3))} {c e : Fin p}
      (hs : V S) (hc : M S c) (he : M S e) (hne : c ≠ e) : b S c ≠ b S e := by
    by_cases hcy : full (insert y S) = c
    · simp [b, hcy, hne]
    · have hcx := (hx_or_y hs hc).resolve_right hcy
      have hex : full (insert x S) ≠ e := fun h => hne (hcx.symm.trans h)
      have hey := (hx_or_y hs he).resolve_left hex
      simp [b, hey, hne.symm]
  have hlocal {S T : Finset (Fin (2 * p - 3))} (hs : V S) (ht : V T)
      (hI : (S ∩ T).card = p - 4) {z : Fin (2 * p - 3)} (hzS : z ∉ S) (hzT : z ∉ T) :
      full (insert z S) ≠ full (insert z T) := by
    have hI' : insert z S ∩ insert z T = insert z (S ∩ T) := by
      ext a
      simp only [mem_insert, mem_inter]
      tauto
    apply distinct_of_intersection hp full hfull
    · rw [card_insert_of_notMem hzS, hs.1]; omega
    · rw [card_insert_of_notMem hzT, ht.1]; omega
    · rw [hI', card_insert_of_notMem (fun h => hzS (mem_inter.mp h).1), hI]
      omega
  refine ⟨p, pp, hp, x, y, hxy, full, b, fun _ _ => q₀, ?_, ?_, ?_⟩
  · intro S hs a ha t ht _ _ _ _ hat h
    exact hat (injective_star hp full hfull S hs.1 (mem_compl.mpr ha) (mem_compl.mpr ht) h)
  · intro S T hs ht hi c hc ht'
    refine ⟨rfl, ?_⟩
    by_cases hsy : full (insert y S) = c
    · have hty : full (insert y T) ≠ c :=
        fun h => hlocal hs ht hi hs.2.2 ht.2.2 (hsy.trans h.symm)
      simp [b, hsy, hty]
    · have hsx := (hx_or_y hs hc).resolve_right hsy
      have htx : full (insert x T) ≠ c :=
        fun h => hlocal hs ht hi hs.2.1 ht.2.1 (hsx.trans h.symm)
      have hty := (hx_or_y ht ht').resolve_left htx
      simp [b, hsy, hty]
  · dsimp only
    intro i h
    have preserved {u v : Fin (2 * (2 * p - 5).choose (p - 3) / 2 ^ (p - 3)) × Bool}
        (h : ∃ S c e, V S ∧ M S c ∧ M S e ∧ c ≠ e ∧ q₀ = u.1 ∧ q₀ = v.1 ∧
          xor (b S c) u.2 ≠ xor (b S e) v.2) : u.2 = v.2 := by
      obtain ⟨S,c,e,hs,hc,he,hce,_,_,hxor⟩ := h
      have hne := unique_label hs hc he hce
      cases hb₁ : b S c <;> cases hb₂ : b S e <;> cases hu : u.2 <;> cases hv : v.2 <;>
        simp_all [Bool.xor]
    have same_end {u v : Fin (2 * (2 * p - 5).choose (p - 3) / 2 ^ (p - 3)) × Bool}
        (h : ReflTransGen (fun u v => ∃ S c e, V S ∧ M S c ∧ M S e ∧ c ≠ e ∧
          q₀ = u.1 ∧ q₀ = v.1 ∧ xor (b S c) u.2 ≠ xor (b S e) v.2) u v) :
        u.2 = v.2 := by
      induction h with
      | refl => rfl
      | tail _ step ih => exact ih.trans (preserved step)
    exact Bool.false_ne_true (same_end h)

/-- Restrict a completed coloring to obtain the ordinary one-point coloring. -/
theorem one_point_iff :
    H1 ↔ OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1.H1 := by
  refine ⟨fun h => main h label_exists, ?_⟩
  intro h
  have htwo := OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1.main h
    OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1.symmetric_implications
  obtain ⟨p, pp, hp, full, hf⟩ :=
    OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1.main htwo omitted_injective
  refine ⟨p, pp, hp, ⟨0, by omega⟩, full, ?_⟩
  intro S hs _ a ha t ht _ _ hn he
  exact hn (injective_star hp full hf S hs (mem_compl.mpr ha) (mem_compl.mpr ht) he)

end OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1_H1_R1
