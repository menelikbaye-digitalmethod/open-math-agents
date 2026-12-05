import OMAStatements.S_arxiv_2105_09797

namespace OMA.P_arxiv_2105_09797

open OMA.S_arxiv_2105_09797

section general

variable {V : Type} {G : SimpleGraph V}

lemma dom_mono {D D' : Finset V} (h : IsDominating G D) (hs : D ⊆ D') : IsDominating G D' := by
  intro v
  obtain ⟨u, hu, h⟩ := h v
  exact ⟨u, hs hu, h⟩

variable [DecidableEq V]

/-- A minimal dominating set: every member has a private closed neighbour. -/
lemma private_of_minimal {D : Finset V} (h : IsMinimalDominating G D) {u : V} (hu : u ∈ D) :
    ∃ p, (p = u ∨ G.Adj u p) ∧ ∀ w ∈ D, (p = w ∨ G.Adj w p) → w = u := by
  have hnd : ¬ IsDominating G (D.erase u) := h.2 _ (Finset.erase_ssubset hu)
  simp only [IsDominating, not_forall, not_exists, not_and] at hnd
  obtain ⟨p, hp⟩ := hnd
  have huniq : ∀ w ∈ D, (p = w ∨ G.Adj w p) → w = u := by
    intro w hw hwp
    by_contra hne
    exact hp w (Finset.mem_erase.2 ⟨hne, hw⟩) hwp
  obtain ⟨w, hw, hwp⟩ := h.1 p
  have := huniq w hw hwp
  subst this
  exact ⟨p, hwp, huniq⟩

lemma minimal_of_private {D : Finset V} (hd : IsDominating G D)
    (hp : ∀ u ∈ D, ∃ p, (p = u ∨ G.Adj u p) ∧ ∀ w ∈ D, (p = w ∨ G.Adj w p) → w = u) :
    IsMinimalDominating G D := by
  refine ⟨hd, fun D' hD' hdom => ?_⟩
  obtain ⟨u, huD, huD'⟩ := Finset.exists_of_ssubset hD'
  obtain ⟨p, -, huniq⟩ := hp u huD
  obtain ⟨w, hw, hwp⟩ := hdom p
  have := huniq w (hD'.1 hw) hwp
  subst this
  exact huD' hw

variable [Fintype V]

lemma exists_minimal (G : SimpleGraph V) [Nonempty V] :
    ∃ E : Finset V, IsMinimalDominating G E ∧ E.Nonempty := by
  classical
  have hne : (Finset.univ.powerset.filter (fun E : Finset V => IsDominating G E)).Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    intro v
    exact ⟨v, Finset.mem_univ v, Or.inl rfl⟩
  obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hE hmin
  refine ⟨E, ⟨hE, fun D' hD' hdom => ?_⟩, ?_⟩
  · have := hmin D' hdom
    have := Finset.card_lt_card hD'
    omega
  · obtain ⟨u, hu, -⟩ := hE (Classical.arbitrary V)
    exact ⟨u, hu⟩

end general

section prod

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}

lemma cn_prod (x y : V × W) :
    (y = x ∨ (strongProd G H).Adj x y) ↔
      ((y.1 = x.1 ∨ G.Adj x.1 y.1) ∧ (y.2 = x.2 ∨ H.Adj x.2 y.2)) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [strongProd, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨-, h1, h2⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨h1.imp_left Eq.symm, h2.imp_left Eq.symm⟩
  · rintro ⟨h1, h2⟩
    by_cases h : c = a ∧ d = b
    · exact Or.inl h
    · right
      refine ⟨fun h' => h ?_, h1.imp_left Eq.symm, h2.imp_left Eq.symm⟩
      simp only [Prod.mk.injEq] at h'
      exact ⟨h'.1.symm, h'.2.symm⟩

lemma prod_dom {D : Finset V} {E : Finset W} (hD : IsDominating G D) (hE : IsDominating H E) :
    IsDominating (strongProd G H) (D ×ˢ E) := by
  rintro ⟨g, h⟩
  obtain ⟨u, hu, hgu⟩ := hD g
  obtain ⟨w, hw, hhw⟩ := hE h
  exact ⟨(u, w), Finset.mem_product.2 ⟨hu, hw⟩, (cn_prod (u, w) (g, h)).2 ⟨hgu, hhw⟩⟩

lemma prod_minimal {D : Finset V} {E : Finset W} (hD : IsMinimalDominating G D)
    (hE : IsMinimalDominating H E) : IsMinimalDominating (strongProd G H) (D ×ˢ E) := by
  refine minimal_of_private (prod_dom hD.1 hE.1) ?_
  rintro ⟨u, w⟩ huw
  rw [Finset.mem_product] at huw
  obtain ⟨p, hp, hpu⟩ := private_of_minimal hD huw.1
  obtain ⟨q, hq, hqw⟩ := private_of_minimal hE huw.2
  refine ⟨(p, q), (cn_prod (u, w) (p, q)).2 ⟨hp, hq⟩, ?_⟩
  rintro ⟨u', w'⟩ hmem hc
  rw [Finset.mem_product] at hmem
  have hc' := (cn_prod (u', w') (p, q)).1 hc
  rw [hpu u' hmem.1 hc'.1, hqw w' hmem.2 hc'.2]

end prod

theorem part1 (V W : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hw : WellDominated (strongProd G H)) : WellDominated G ∧ WellDominated H := by
  constructor
  · intro D hD D' hD'
    obtain ⟨E, hE, hEne⟩ := exists_minimal H
    have := hw _ (prod_minimal hD hE) _ (prod_dom hD' hE.1)
    rw [Finset.card_product, Finset.card_product] at this
    exact Nat.le_of_mul_le_mul_right this hEne.card_pos
  · intro E hE E' hE'
    obtain ⟨D, hD, hDne⟩ := exists_minimal G
    have := hw _ (prod_minimal hD hE) _ (prod_dom hD.1 hE')
    rw [Finset.card_product, Finset.card_product] at this
    exact Nat.le_of_mul_le_mul_left this hDne.card_pos

section complete

variable {n : ℕ} {W : Type} [DecidableEq W] {H : SimpleGraph W}

lemma cn_top (x y : Fin n × W) :
    (y = x ∨ (strongProd (⊤ : SimpleGraph (Fin n)) H).Adj x y) ↔ (y.2 = x.2 ∨ H.Adj x.2 y.2) := by
  rw [cn_prod]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_cases hc : y.1 = x.1
    · exact Or.inl hc
    · exact Or.inr (by simpa [eq_comm] using hc)

lemma snd_dom (hn : 0 < n) {S : Finset (Fin n × W)}
    (hS : IsDominating (strongProd (⊤ : SimpleGraph (Fin n)) H) S) :
    IsDominating H (S.image Prod.snd) := by
  intro v
  obtain ⟨s, hs, hsv⟩ := hS (⟨0, hn⟩, v)
  exact ⟨s.2, Finset.mem_image_of_mem _ hs, (cn_top s (⟨0, hn⟩, v)).1 hsv⟩

theorem part2 (hn : 0 < n) [Fintype W] [Nonempty W] (hw : WellDominated H) :
    WellDominated (strongProd (⊤ : SimpleGraph (Fin n)) H) := by
  intro S hS S' hS'
  -- the second coordinate is injective on a minimal dominating set
  have hinj : Set.InjOn Prod.snd (S : Set (Fin n × W)) := by
    intro s hs t ht hst
    obtain ⟨p, hp, huniq⟩ := private_of_minimal hS hs
    have hp' := (cn_top s p).1 hp
    have : t = s := huniq t ht ((cn_top t p).2 (by rw [← hst]; exact hp'))
    exact this.symm
  have hcard : (S.image Prod.snd).card = S.card := Finset.card_image_of_injOn hinj
  have hmin : IsMinimalDominating H (S.image Prod.snd) := by
    refine minimal_of_private (snd_dom hn hS.1) ?_
    intro h hh
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨p, hp, huniq⟩ := private_of_minimal hS hs
    refine ⟨p.2, (cn_top s p).1 hp, ?_⟩
    intro w hw' hwp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw'
    have := huniq t ht ((cn_top t p).2 hwp)
    rw [this]
  have h1 := hw _ hmin _ (snd_dom hn hS')
  have h2 : (S'.image Prod.snd).card ≤ S'.card := Finset.card_image_le
  omega

end complete

theorem main_proof :
    (∀ (V W : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        [Fintype W] [DecidableEq W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W),
        WellDominated (strongProd G H) → WellDominated G ∧ WellDominated H) ∧
    (∀ (n : ℕ), 0 < n → ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
        (H : SimpleGraph W),
        WellDominated H → WellDominated (strongProd (⊤ : SimpleGraph (Fin n)) H)) :=
  ⟨fun V W _ _ _ _ _ _ G H hw => part1 V W G H hw,
    fun _ hn _ _ _ _ _ hw => part2 hn hw⟩

end OMA.P_arxiv_2105_09797

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_09797.main :=
  OMA.P_arxiv_2105_09797.main_proof
