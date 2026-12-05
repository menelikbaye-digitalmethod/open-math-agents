import OMAReductions.R_Erdos352_erdos_352_R2

-- Step Erdos352.erdos_352.R2.H1: hypothesis H1 of reduction Erdos352.erdos_352.R2
-- Credit: @Qwert-ly

namespace OMA.P_Erdos352_erdos_352_R2_H1

private def D (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def U (F : Finset (Finset (ℝ × ℝ))) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ s ∈ F, p ∈ convexHull ℝ (s : Set (ℝ × ℝ))}

private lemma D_cyc (p q r : ℝ × ℝ) : D p q r = D q r p := by
  dsimp [D]
  ring

private lemma D_affine_left (p₁ p₂ q r : ℝ × ℝ) {a b : ℝ} (hab : a + b = 1) :
    D (a • p₁ + b • p₂) q r = a * D p₁ q r + b * D p₂ q r := by
  simp only [D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have ha : a = 1 - b := by linarith
  subst ha
  ring

private lemma lt_of_convex_comb {x y c a b : ℝ}
    (hx : x < c) (hy : y < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_mul, one_mul, zero_add]
    exact hy
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx hapos
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
    have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private lemma gt_of_convex_comb {x y c a b : ℝ}
    (hx : c < x) (hy : c < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    c < a * x + b * y := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_mul, one_mul, zero_add]
    exact hy
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * c < a * x := mul_lt_mul_of_pos_left hx hapos
    have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
    have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private lemma convex_D_lt_left (q r : ℝ × ℝ) (c : ℝ) :
    Convex ℝ {p : ℝ × ℝ | D p q r < c} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change D (a • p₁ + b • p₂) q r < c
  rw [D_affine_left p₁ p₂ q r hab]
  exact lt_of_convex_comb hp₁ hp₂ ha hb hab

private lemma convex_D_gt_left (q r : ℝ × ℝ) (c : ℝ) :
    Convex ℝ {p : ℝ × ℝ | c < D p q r} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change c < D (a • p₁ + b • p₂) q r
  rw [D_affine_left p₁ p₂ q r hab]
  exact gt_of_convex_comb hp₁ hp₂ ha hb hab

private lemma convex_D_lt_mid (p r : ℝ × ℝ) (c : ℝ) :
    Convex ℝ {q : ℝ × ℝ | D p q r < c} := by
  have heq : {q : ℝ × ℝ | D p q r < c} = {q : ℝ × ℝ | D q r p < c} := by
    ext q
    simp only [Set.mem_setOf_eq, D_cyc]
  rw [heq]
  exact convex_D_lt_left r p c

private lemma convex_D_gt_mid (p r : ℝ × ℝ) (c : ℝ) :
    Convex ℝ {q : ℝ × ℝ | c < D p q r} := by
  have heq : {q : ℝ × ℝ | c < D p q r} = {q : ℝ × ℝ | c < D q r p} := by
    ext q
    simp only [Set.mem_setOf_eq, D_cyc]
  rw [heq]
  exact convex_D_gt_left r p c

private lemma convex_D_lt_right (p q : ℝ × ℝ) (c : ℝ) :
    Convex ℝ {r : ℝ × ℝ | D p q r < c} := by
  have heq : {r : ℝ × ℝ | D p q r < c} = {r : ℝ × ℝ | D r p q < c} := by
    ext r
    simp only [Set.mem_setOf_eq]
    rw [D_cyc p q r, D_cyc q r p]
  rw [heq]
  exact convex_D_lt_left p q c

private lemma convex_D_gt_right (p q : ℝ × ℝ) (c : ℝ) :
    Convex ℝ {r : ℝ × ℝ | c < D p q r} := by
  have heq : {r : ℝ × ℝ | c < D p q r} = {r : ℝ × ℝ | c < D r p q} := by
    ext r
    simp only [Set.mem_setOf_eq]
    rw [D_cyc p q r, D_cyc q r p]
  rw [heq]
  exact convex_D_gt_left p q c

private lemma D_lt_convexHull {C₁ C₂ C₃ : Set (ℝ × ℝ)}
    (h : ∀ p ∈ C₁, ∀ q ∈ C₂, ∀ r ∈ C₃, D p q r < 2) :
    ∀ p ∈ convexHull ℝ C₁, ∀ q ∈ convexHull ℝ C₂, ∀ r ∈ convexHull ℝ C₃, D p q r < 2 := by
  have h1 : ∀ p ∈ convexHull ℝ C₁, ∀ q ∈ C₂, ∀ r ∈ C₃, D p q r < 2 := by
    intro p hp q hq r hr
    exact convexHull_min (fun x hx => h x hx q hq r hr) (convex_D_lt_left q r 2) hp
  have h2 : ∀ p ∈ convexHull ℝ C₁, ∀ q ∈ convexHull ℝ C₂, ∀ r ∈ C₃, D p q r < 2 := by
    intro p hp q hq r hr
    exact convexHull_min (fun y hy => h1 p hp y hy r hr) (convex_D_lt_mid p r 2) hq
  intro p hp q hq r hr
  exact convexHull_min (fun z hz => h2 p hp q hq z hz) (convex_D_lt_right p q 2) hr

private lemma D_gt_convexHull {C₁ C₂ C₃ : Set (ℝ × ℝ)}
    (h : ∀ p ∈ C₁, ∀ q ∈ C₂, ∀ r ∈ C₃, 2 < D p q r) :
    ∀ p ∈ convexHull ℝ C₁, ∀ q ∈ convexHull ℝ C₂, ∀ r ∈ convexHull ℝ C₃, 2 < D p q r := by
  have h1 : ∀ p ∈ convexHull ℝ C₁, ∀ q ∈ C₂, ∀ r ∈ C₃, 2 < D p q r := by
    intro p hp q hq r hr
    exact convexHull_min (fun x hx => h x hx q hq r hr) (convex_D_gt_left q r 2) hp
  have h2 : ∀ p ∈ convexHull ℝ C₁, ∀ q ∈ convexHull ℝ C₂, ∀ r ∈ C₃, 2 < D p q r := by
    intro p hp q hq r hr
    exact convexHull_min (fun y hy => h1 p hp y hy r hr) (convex_D_gt_mid p r 2) hq
  intro p hp q hq r hr
  exact convexHull_min (fun z hz => h2 p hp q hq z hz) (convex_D_gt_right p q 2) hr

private lemma D_dichotomy {C₁ C₂ C₃ : Set (ℝ × ℝ)}
    (hc₁ : IsPreconnected C₁) (hc₂ : IsPreconnected C₂) (hc₃ : IsPreconnected C₃)
    (havoid : ∀ p ∈ C₁, ∀ q ∈ C₂, ∀ r ∈ C₃, D p q r ≠ 2) :
    (∀ p ∈ C₁, ∀ q ∈ C₂, ∀ r ∈ C₃, D p q r < 2) ∨
    (∀ p ∈ C₁, ∀ q ∈ C₂, ∀ r ∈ C₃, 2 < D p q r) := by
  by_contra h
  push_neg at h
  obtain ⟨⟨p₁, hp₁, q₁, hq₁, r₁, hr₁, hge⟩, ⟨p₂, hp₂, q₂, hq₂, r₂, hr₂, hle⟩⟩ := h
  have hconn : IsPreconnected (C₁ ×ˢ (C₂ ×ˢ C₃)) := hc₁.prod (hc₂.prod hc₃)
  have hcont : Continuous (fun v : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => D v.1 v.2.1 v.2.2) := by
    dsimp [D]
    fun_prop
  obtain ⟨v, hv, hhit⟩ := hconn.intermediate_value
    (show (p₂, q₂, r₂) ∈ C₁ ×ˢ (C₂ ×ˢ C₃) from ⟨hp₂, hq₂, hr₂⟩)
    (show (p₁, q₁, r₁) ∈ C₁ ×ˢ (C₂ ×ˢ C₃) from ⟨hp₁, hq₁, hr₁⟩)
    hcont.continuousOn
    (show (2 : ℝ) ∈ Set.Icc (D p₂ q₂ r₂) (D p₁ q₁ r₁) from ⟨hle, hge⟩)
  exact havoid v.1 hv.1 v.2.1 hv.2.1 v.2.2 hv.2.2 hhit

private lemma merge_step (F : Finset (Finset (ℝ × ℝ)))
    (havoid : ∀ p ∈ U F, ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2)
    {s t : Finset (ℝ × ℝ)} (hs : s ∈ F) (ht : t ∈ F) (hne : s ≠ t)
    (hnd : ¬ Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) :
    ∃ F' : Finset (Finset (ℝ × ℝ)),
      F'.card < F.card ∧
      U F ⊆ U F' ∧
      ∀ p ∈ U F', ∀ q ∈ U F', ∀ r ∈ U F', D p q r ≠ 2 := by
  classical
  let st : Finset (ℝ × ℝ) := s ∪ t
  let F' : Finset (Finset (ℝ × ℝ)) := insert st ((F.erase s).erase t)
  have hcard : F'.card < F.card := by
    have ht' : t ∈ F.erase s := Finset.mem_erase.mpr ⟨hne.symm, ht⟩
    have hc1 : (F.erase s).card = F.card - 1 := Finset.card_erase_of_mem hs
    have hc2 : ((F.erase s).erase t).card = (F.erase s).card - 1 := Finset.card_erase_of_mem ht'
    have hpos1 : 0 < (F.erase s).card := Finset.card_pos.mpr ⟨t, ht'⟩
    have hle : F'.card ≤ ((F.erase s).erase t).card + 1 := Finset.card_insert_le _ _
    omega
  have hsub : U F ⊆ U F' := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hx
    by_cases hus : u = s
    · refine ⟨st, Finset.mem_insert_self _ _, ?_⟩
      subst hus
      exact convexHull_mono (by exact_mod_cast Finset.subset_union_left (s₁ := u) (s₂ := t)) hxu
    · by_cases hut : u = t
      · refine ⟨st, Finset.mem_insert_self _ _, ?_⟩
        subst hut
        exact convexHull_mono (by exact_mod_cast Finset.subset_union_right (s₁ := s) (s₂ := u)) hxu
      · refine ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hut, Finset.mem_erase.mpr ⟨hus, hu⟩⟩), hxu⟩
  obtain ⟨x₀, hxs, hxt⟩ := Set.not_disjoint_iff.mp hnd
  let M : Set (ℝ × ℝ) := convexHull ℝ (s : Set (ℝ × ℝ)) ∪ convexHull ℝ (t : Set (ℝ × ℝ))
  have hMconn : IsPreconnected M :=
    ((convex_convexHull ℝ (s : Set (ℝ × ℝ))).isPreconnected).union x₀ hxs hxt
      ((convex_convexHull ℝ (t : Set (ℝ × ℝ))).isPreconnected)
  have hMsub : M ⊆ U F := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨s, hs, hx⟩
    · exact ⟨t, ht, hx⟩
  have hstsub : convexHull ℝ (st : Set (ℝ × ℝ)) ⊆ convexHull ℝ M := by
    apply convexHull_mono
    intro x hx
    rw [Finset.coe_union] at hx
    rcases hx with hx | hx
    · exact Or.inl (subset_convexHull ℝ (s : Set (ℝ × ℝ)) hx)
    · exact Or.inr (subset_convexHull ℝ (t : Set (ℝ × ℝ)) hx)
  let base (u : Finset (ℝ × ℝ)) : Set (ℝ × ℝ) :=
    if u = st then M else convexHull ℝ (u : Set (ℝ × ℝ))
  have hbase_conn : ∀ u ∈ F', IsPreconnected (base u) := by
    intro u _
    dsimp [base]
    split_ifs
    · exact hMconn
    · exact (convex_convexHull ℝ (u : Set (ℝ × ℝ))).isPreconnected
  have hbase_sub : ∀ u ∈ F', base u ⊆ U F := by
    intro u hu
    dsimp [base]
    split_ifs with h
    · exact hMsub
    · have huF : u ∈ F := by
        have hmem := (Finset.mem_insert.mp hu).resolve_left h
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
      intro x hx
      exact ⟨u, huF, hx⟩
  have hbase_hull : ∀ u ∈ F', convexHull ℝ (u : Set (ℝ × ℝ)) ⊆ convexHull ℝ (base u) := by
    intro u _
    dsimp [base]
    split_ifs with h
    · subst h
      exact hstsub
    · exact subset_convexHull ℝ (convexHull ℝ (u : Set (ℝ × ℝ)))
  have havoid' : ∀ p ∈ U F', ∀ q ∈ U F', ∀ r ∈ U F', D p q r ≠ 2 := by
    intro p hp q hq r hr
    obtain ⟨a, ha, hpa⟩ := hp
    obtain ⟨b, hb, hqb⟩ := hq
    obtain ⟨c, hc, hrc⟩ := hr
    have hbase_avoid : ∀ x ∈ base a, ∀ y ∈ base b, ∀ z ∈ base c, D x y z ≠ 2 :=
      fun x hx y hy z hz =>
        havoid x (hbase_sub a ha hx) y (hbase_sub b hb hy) z (hbase_sub c hc hz)
    rcases D_dichotomy (hbase_conn a ha) (hbase_conn b hb) (hbase_conn c hc) hbase_avoid with
      hlt | hgt
    · exact ne_of_lt (D_lt_convexHull hlt p (hbase_hull a ha hpa) q (hbase_hull b hb hqb)
        r (hbase_hull c hc hrc))
    · exact ne_of_gt (D_gt_convexHull hgt p (hbase_hull a ha hpa) q (hbase_hull b hb hqb)
        r (hbase_hull c hc hrc))
  exact ⟨F', hcard, hsub, havoid'⟩

end OMA.P_Erdos352_erdos_352_R2_H1

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R2.H1 := by
  open OMA.P_Erdos352_erdos_352_R2_H1 in
  change ∀ F : Finset (Finset (ℝ × ℝ)),
    (∀ p ∈ U F, ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2) →
    ∃ T : Finset (Finset (ℝ × ℝ)), U F ⊆ U T ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
        Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) ∧
      (∀ p ∈ U T, ∀ q ∈ U T, ∀ r ∈ U T, D p q r ≠ 2)
  have hmain : ∀ n : ℕ, ∀ F : Finset (Finset (ℝ × ℝ)), F.card = n →
      (∀ p ∈ U F, ∀ q ∈ U F, ∀ r ∈ U F, D p q r ≠ 2) →
      ∃ T : Finset (Finset (ℝ × ℝ)), U F ⊆ U T ∧
        (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
          Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))) ∧
        (∀ p ∈ U T, ∀ q ∈ U T, ∀ r ∈ U T, D p q r ≠ 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hcard havoid
      by_cases hdisj : ∀ s ∈ F, ∀ t ∈ F, s ≠ t →
          Disjoint (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set (ℝ × ℝ)))
      · exact ⟨F, Set.Subset.rfl, hdisj, havoid⟩
      · push_neg at hdisj
        obtain ⟨s, hs, t, ht, hne, hnd⟩ := hdisj
        obtain ⟨F', hlt, hsub, havoid'⟩ := merge_step F havoid hs ht hne hnd
        rw [hcard] at hlt
        obtain ⟨T, hsub', hdisjT, havoidT⟩ := ih F'.card hlt F' rfl havoid'
        exact ⟨T, hsub.trans hsub', hdisjT, havoidT⟩
  intro F havoid
  exact hmain F.card F rfl havoid
