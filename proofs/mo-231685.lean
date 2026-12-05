import OMAStatements.S_mo_231685

open OMA.S_mo_231685
open scoped BigOperators

private theorem orderFromMin {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {s : Finset α} {r : α → β} {q : α → γ} (hr : Function.Injective r)
    {a : α} (ha : a ∈ s) (hmin : ∀ u ∈ s, r a ≤ r u)
    (hqmin : ∀ u ∈ s, u ≠ a → q a < q u)
    (hBet : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, between r u v w → between q u v w) :
    ∀ u ∈ s, ∀ v ∈ s, r u < r v ↔ q u < q v := by
  have himp (u : α) (hu : u ∈ s) (v : α) (hv : v ∈ s) (h : r u < r v) : q u < q v := by
    by_cases hEq : u = a
    · subst u
      exact hqmin v hv (fun he => h.ne (by rw [he]))
    · have hlt : r a < r u := lt_of_le_of_ne (hmin u hu) (fun he => hEq (hr he).symm)
      rcases hBet a ha u hu v hv (Or.inl ⟨hlt, h⟩) with hp | hp
      · exact hp.2
      · exact (hp.2.not_ge (hqmin u hu hEq).le).elim
  intro u hu v hv
  constructor
  · exact himp u hu v hv
  · intro h
    rcases lt_trichotomy (r u) (r v) with hlt | heq | hgt
    · exact hlt
    · exact (h.ne (congrArg q (hr heq))).elim
    · exact (h.not_gt (himp v hv u hu hgt)).elim

private theorem orderFromBetweenness {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {s : Finset α} {r : α → β} {q : α → γ} (hr : Function.Injective r) (hq : Function.Injective q) :
    (∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, between r u v w ↔ between q u v w) → sameOrder s r q := by
  classical
  intro hBet
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s r hs
    by_cases hSide : ∃ v ∈ s, q a < q v
    · obtain ⟨z, hz, hza⟩ := hSide
      refine Or.inl (orderFromMin hr ha hmin ?_ (fun u hu v hv w hw => (hBet u hu v hv w hw).mp))
      intro v hv hne
      by_contra hn
      have hva : q v < q a := lt_of_le_of_ne (le_of_not_gt hn) (fun he => hne (hq he))
      have h := (hBet v hv a ha z hz).mpr (Or.inl ⟨hva, hza⟩)
      exact h.elim (fun h => h.1.not_ge (hmin v hv)) (fun h => h.1.not_ge (hmin z hz))
    · refine Or.inr (orderFromMin (q := fun u => OrderDual.toDual (q u)) hr ha hmin ?_ ?_)
      · intro v hv hne
        change q v < q a
        exact lt_of_le_of_ne (le_of_not_gt (fun h => hSide ⟨v, hv, h⟩)) (fun he => hne (hq he))
      · intro u hu v hv w hw h
        rcases (hBet u hu v hv w hw).mp h with h | h
        · exact Or.inr ⟨h.2, h.1⟩
        · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inl (fun u hu => (hs ⟨u, hu⟩).elim)

private theorem sameOrder_between {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {s : Finset α} {r : α → β} {q : α → γ} (h : sameOrder s r q)
    {u v w : α} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    between r u v w ↔ between q u v w := by
  rcases h with h | h
  · simp only [between, h u hu v hv, h v hv w hw, h w hw v hv, h v hv u hu]
  · simp only [between, h u hu v hv, h v hv w hw, h w hw v hv, h v hv u hu]
    tauto

private theorem between_distinct {α β : Type*} [LinearOrder β] {r : α → β} {u v w : α}
    (h : between r u v w) : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  rcases h with h | h
  · exact ⟨fun e => h.1.ne (congrArg r e), fun e => (h.1.trans h.2).ne (congrArg r e),
      fun e => h.2.ne (congrArg r e)⟩
  · exact ⟨fun e => h.2.ne' (congrArg r e), fun e => (h.1.trans h.2).ne' (congrArg r e),
      fun e => h.1.ne' (congrArg r e)⟩

private theorem rankAfter_injective {n : ℕ} (T : Tour n) (a : Fin (n + 1)) :
    Function.Injective (rankAfter T a) := fun _ _ h => T.injective (sub_left_inj.mp h)

private theorem quartet_card {n : ℕ} {a u v w : Fin (n + 1)}
    (hua : u ≠ a) (hva : v ≠ a) (hwa : w ≠ a)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (quartet (a, u, v, w)).card = 4 := by
  have h₁ : a ∉ ({u, v, w} : Finset (Fin (n + 1))) := by simp [hua.symm, hva.symm, hwa.symm]
  have h₂ : u ∉ ({v, w} : Finset (Fin (n + 1))) := by simp [huv, huw]
  have h₃ : v ∉ ({w} : Finset (Fin (n + 1))) := by simp [hvw]
  simp [quartet, Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
    Finset.card_insert_of_notMem h₃]

private theorem distinct_of_quartet_card {n : ℕ} (Q : Query n) (h : (quartet Q).card = 4) :
    Q.2.1 ≠ Q.1 ∧ Q.2.2.1 ≠ Q.1 ∧ Q.2.2.2 ≠ Q.1 := by
  rcases Q with ⟨a,u,v,w⟩
  change ({a,u,v,w} : Finset (Fin (n + 1))).card = 4 at h
  have hTail : ({u,v,w} : Finset (Fin (n + 1))).card ≤ 3 := by
    have h₁ := Finset.card_insert_le (s := ({v,w} : Finset (Fin (n + 1)))) u
    have h₂ := Finset.card_insert_le (s := ({w} : Finset (Fin (n + 1)))) v
    rw [Finset.card_singleton] at h₂
    omega
  have hNew : a ∉ ({u,v,w} : Finset (Fin (n + 1))) := by
    intro ha
    rw [Finset.insert_eq_of_mem ha] at h
    omega
  simpa [ne_comm] using hNew

private theorem compatible_iff_independent {n : ℕ} (ok : Tour n → Prop)
    (s : Finset (Fin (n + 1))) : compatible ok s ↔ independent (forbiddenQuartets ok) s := by
  classical
  constructor
  · intro h Q hQ hsub
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨_, hCard, ⟨T, hT, hBt⟩, U, hU, hBu⟩ := Finset.mem_filter.mp hz
    obtain ⟨hua, hva, hwa⟩ := distinct_of_quartet_card z hCard
    have ha : z.1 ∈ s := hsub (by simp [quartet])
    have hu : z.2.1 ∈ s.erase z.1 := Finset.mem_erase.mpr ⟨hua, hsub (by simp [quartet])⟩
    have hv : z.2.2.1 ∈ s.erase z.1 := Finset.mem_erase.mpr ⟨hva, hsub (by simp [quartet])⟩
    have hw : z.2.2.2 ∈ s.erase z.1 := Finset.mem_erase.mpr ⟨hwa, hsub (by simp [quartet])⟩
    exact hBu ((sameOrder_between (h T hT U hU _ ha) hu hv hw).mp hBt)
  · intro h T hT U hU a ha
    apply orderFromBetweenness (rankAfter_injective T a) (rankAfter_injective U a)
    intro u hu v hv w hw
    have hDist (t : Tour n) (ht : between (rankAfter t a) u v w) : (quartet (a,u,v,w)).card = 4 := by
      obtain ⟨huv, huw, hvw⟩ := between_distinct ht
      exact quartet_card (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hv)
        (Finset.ne_of_mem_erase hw) huv huw hvw
    have hSub : quartet (a,u,v,w) ⊆ s := by
      simp only [quartet, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨ha, Finset.mem_of_mem_erase hu, Finset.mem_of_mem_erase hv, Finset.mem_of_mem_erase hw⟩
    have hNo (t₁ t₂ : Tour n) (h₁ : ok t₁) (h₂ : ok t₂) (hb₁ : between (rankAfter t₁ a) u v w)
        (hb₂ : ¬ between (rankAfter t₂ a) u v w) : False := by
      have hF : quartet (a,u,v,w) ∈ forbiddenQuartets ok :=
        Finset.mem_image.mpr ⟨(a,u,v,w), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hDist t₁ hb₁, ⟨t₁,h₁,hb₁⟩, t₂,h₂,hb₂⟩, rfl⟩
      exact h _ hF hSub
    exact ⟨fun hb => by_contra (hNo T U hT hU hb), fun hb => by_contra (hNo U T hU hT hb)⟩

private theorem flat_four (k : ℕ) (s : Finset (Fin 4)) :
    maximalCompatible (kOptimal (fun _ _ => (0 : ℝ)) k) s ↔ s.card = 3 := by
  classical
  let ok : Tour 3 → Prop := kOptimal (fun _ _ => (0 : ℝ)) k
  change maximalCompatible ok s ↔ _
  have hOk (T : Tour 3) : ok T := by simp [ok, kOptimal, tourWeight]
  have hBad : (Finset.univ : Finset (Fin 4)) ∈ forbiddenQuartets ok := by
    let T : Tour 3 := Equiv.refl _
    let U : Tour 3 := Equiv.swap 1 2
    have hQuartet : quartet ((0 : Fin 4), 1, 2, 3) = Finset.univ := by decide
    have hT : between (rankAfter T 0) 1 2 3 := by
      unfold between
      decide +revert
    have hU : ¬ between (rankAfter U 0) 1 2 3 := by
      unfold between
      decide +revert
    refine Finset.mem_image.mpr ⟨(0,1,2,3), Finset.mem_filter.mpr ?_, hQuartet⟩
    exact ⟨Finset.mem_univ _, by simp [hQuartet], ⟨T,hOk T,hT⟩, U,hOk U,hU⟩
  have hSmall (s : Finset (Fin 4)) (hs : s.card ≤ 3) : compatible ok s := by
    apply (compatible_iff_independent ok s).mpr
    intro Q hQ hsub
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hQ
    have h := (Finset.mem_filter.mp hz).2.1
    have hh := Finset.card_le_card hsub
    omega
  have hLarge (s : Finset (Fin 4)) (hs : compatible ok s) : s.card ≤ 3 := by
    have hne := (compatible_iff_independent ok s).mp hs _ hBad
    by_contra hn
    have h := Finset.card_le_univ s
    simp only [Fintype.card_fin] at h
    have he := Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
      (show (Finset.univ : Finset (Fin 4)).card ≤ s.card by simp; omega)
    exact hne (he ▸ Finset.Subset.rfl)
  constructor
  · rintro ⟨hc, hm⟩
    have hle := hLarge s hc
    by_contra hn
    have hs : s ≠ Finset.univ := by intro he; simp [he] at hle
    have hex : ∃ x, x ∉ s := by
      by_contra hNo
      apply hs
      refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
      intro x _
      by_contra hx
      exact hNo ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hex
    have hi := Finset.card_insert_of_notMem hx
    have hc' := hSmall (insert x s) (by omega)
    exact hx (hm _ (Finset.subset_insert _ _) hc' ▸ Finset.mem_insert_self _ _)
  · intro hs
    refine ⟨hSmall s hs.le, fun t hst ht => ?_⟩
    exact (Finset.eq_of_subset_of_card_le hst (by rw [hs]; exact hLarge t ht)).symm

theorem OMA.solution : type_of% @OMA.S_mo_231685.main := by
  refine ⟨?_, flat_four⟩
  intro n ok
  refine ⟨compatible_iff_independent ok, ?_⟩
  intro s
  simp only [maximalCompatible, compatible_iff_independent]
