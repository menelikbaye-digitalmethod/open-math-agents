import OMAStatements.S_mo_447280

-- Problem: Let $X$ be a finite set of $n$ ($>1$) elements and $\tau$ be a topology on $X$ having exactly $m$ elements. Can we give any description of $m$?
-- Upstream: formal-conjectures statements/mo-447280.lean:0 (declaration OMA.S_mo_447280.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open Set

private lemma ncard_imp_set {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    {s : Set (Fin n) | a ∈ s → b ∈ s}.ncard = 3 * 2 ^ (n - 2) := by
  classical
  let P : Set (Set (Fin n)) := {s | a ∈ s → b ∈ s}
  let Q : Set (Set (Fin n)) := {s | a ∈ s ∧ b ∉ s}
  have hdisj : Disjoint P Q := by
    rw [Set.disjoint_left]
    intro s hsP hsQ
    exact hsQ.2 (hsP hsQ.1)
  have hunion : P ∪ Q = Set.univ := by
    ext s
    simp only [P, Q, mem_union, mem_setOf_eq, mem_univ, iff_true]
    tauto
  have hsum : P.ncard + Q.ncard = 2 ^ n := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite P) (Set.toFinite Q), hunion, Set.ncard_univ]
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]
  let T := {x : Fin n // x ≠ a ∧ x ≠ b}
  let f : Set T → Set (Fin n) := fun u => insert a (Subtype.val '' u)
  have hfinj : Function.Injective f := by
    intro u v huv
    ext ⟨x, hxa, hxb⟩
    have hx : x ∈ f u ↔ x ∈ f v := by rw [huv]
    simp only [f, mem_insert_iff, mem_image, Subtype.exists, exists_and_right, exists_eq_right] at hx
    simpa [hxa, hxb] using hx
  have hrange : Set.range f = Q := by
    ext s
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨mem_insert a _, ?_⟩
      rintro (hba | ⟨⟨x, _, hxb⟩, _, hxeq⟩)
      · exact hab hba.symm
      · exact hxb hxeq
    · rintro ⟨ha, hb⟩
      refine ⟨{x : T | x.1 ∈ s}, ?_⟩
      ext y
      by_cases hya : y = a
      · subst hya; simp [f, ha]
      · by_cases hyb : y = b
        · subst hyb
          simp only [f, mem_insert_iff, mem_image, Subtype.exists, hb, iff_false,
            not_or, not_exists, not_and]
          exact ⟨hab.symm, fun x hx _ => hx.2⟩
        · simp [f, hya, hyb]
          rfl
  have hcardT : Fintype.card T = n - 2 := by
    have heq : Fintype.card T = ((Finset.univ.erase a).erase b).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  have hQ : Q.ncard = 2 ^ (n - 2) := by
    rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ]
    rw [Nat.card_eq_fintype_card, Fintype.card_set, hcardT]
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  change P.ncard = 3 * 2 ^ (n - 2)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_447280.main := by
  intro n hn
  constructor
  · intro t
    classical
    by_cases hall : ∀ a : Fin n, @IsOpen (Fin n) t {a}
    · left
      have huniv : {s : Set (Fin n) | @IsOpen (Fin n) t s} = Set.univ := by
        ext s
        simp only [mem_setOf_eq, mem_univ, iff_true]
        have hs : s = ⋃ a ∈ s, ({a} : Set (Fin n)) := by ext x; simp
        rw [hs]
        exact @isOpen_biUnion _ _ t _ _ (fun a _ => hall a)
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]
    · right
      push Not at hall
      rcases hall with ⟨a, ha_not_open⟩
      let S : Set (Set (Fin n)) := {s | @IsOpen (Fin n) t s ∧ a ∈ s}
      let U : Set (Fin n) := ⋂₀ S
      have hU_open : @IsOpen (Fin n) t U :=
        (Set.toFinite S).isOpen_sInter (fun s hs => hs.1)
      have haU : a ∈ U := fun s hs => hs.2
      have hne : U ≠ {a} := fun h => ha_not_open (h ▸ hU_open)
      have hb_ex : ∃ b ∈ U, b ≠ a := by
        by_contra h
        push Not at h
        apply hne
        ext x
        exact ⟨fun hx => h x hx, fun hx => by rw [mem_singleton_iff.mp hx]; exact haU⟩
      rcases hb_ex with ⟨b, hbU, hba⟩
      have hsub : {s : Set (Fin n) | @IsOpen (Fin n) t s} ⊆ {s : Set (Fin n) | a ∈ s → b ∈ s} := by
        intro s hs ha
        exact hbU s ⟨hs, ha⟩
      calc
        {s : Set (Fin n) | @IsOpen (Fin n) t s}.ncard
            ≤ {s : Set (Fin n) | a ∈ s → b ∈ s}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 3 * 2 ^ (n - 2) := ncard_imp_set hn a b hba.symm
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have := congrArg Fin.val h
      simp [a, b] at this
    refine ⟨{
      IsOpen := fun s => a ∈ s → b ∈ s
      isOpen_univ := fun _ => mem_univ b
      isOpen_inter := fun s u hs hu ⟨has, hau⟩ => ⟨hs has, hu hau⟩
      isOpen_sUnion := fun S hS ⟨s, hsS, has⟩ => ⟨s, hsS, hS s hsS has⟩
    }, ?_⟩
    exact ncard_imp_set hn a b hab
