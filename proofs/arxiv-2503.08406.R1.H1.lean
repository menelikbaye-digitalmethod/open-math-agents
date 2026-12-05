import OMAReductions.R_arxiv_2503_08406_R1

namespace OMA.Sol_arxiv_2503_08406_R1_H1

lemma eq3 {n : ℕ} {p : Finset (Fin n)} {a b c : Fin n} (hp : p.card = 3)
    (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    p = {a, b, c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · rw [hp, Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]

lemma third {n : ℕ} {p : Finset (Fin n)} {a b : Fin n} (hp : p.card = 3)
    (ha : a ∈ p) (hb : b ∈ p) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ p = {a, b, c} := by
  have h1 : ((p.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hp]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
  have hcm : c ∈ (p.erase a).erase b := by rw [hc]; exact Finset.mem_singleton_self c
  simp only [Finset.mem_erase] at hcm
  exact ⟨c, hcm.2.1, hcm.1, eq3 hp ha hb hcm.2.2 hab (Ne.symm hcm.2.1) (Ne.symm hcm.1)⟩

lemma filt2 {n : ℕ} {e : Finset (Fin n)} (q : Fin n → Prop) [DecidablePred q] {t : Fin n}
    (he : e.card = 3) (ht : t ∈ e) (hq : ¬ q t) : (e.filter q).card ≤ 2 := by
  have hs : e.filter q ⊆ e.erase t := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_erase]
    refine ⟨?_, hu.1⟩
    rintro rfl
    exact hq hu.2
  have := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem ht, he] at this
  omega

lemma filt1 {n : ℕ} {e : Finset (Fin n)} (q : Fin n → Prop) [DecidablePred q] {t s : Fin n}
    (he : e.card = 3) (ht : t ∈ e) (hs : s ∈ e) (hts : t ≠ s) (hq : ¬ q t) (hq' : ¬ q s) :
    (e.filter q).card ≤ 1 := by
  have hsub : e.filter q ⊆ (e.erase t).erase s := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, hu.1⟩
    · rintro rfl
      exact hq' hu.2
    · rintro rfl
      exact hq hu.2
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hts.symm, hs⟩),
    Finset.card_erase_of_mem ht, he] at this
  omega

theorem key {n : ℕ} (F : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hI : ∀ e ∈ F, ∀ f ∈ F, ∃ v, v ∈ e ∧ v ∈ f)
    (hR : ∀ u v : Fin n, ∃ e ∈ F, u ∉ e ∧ v ∉ e)
    (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hA : ∀ e ∈ F, x ∈ e ∨ y ∈ e ∨ z ∈ e) :
    (F.filter (fun e => x ∈ e ∧ y ∉ e ∧ z ∉ e)).card +
      (F.filter (fun e => x ∉ e ∧ y ∈ e ∧ z ∈ e)).card ≤ 3 := by
  set P := F.filter (fun e => x ∈ e ∧ y ∉ e ∧ z ∉ e) with hP
  set Q := F.filter (fun e => x ∉ e ∧ y ∈ e ∧ z ∈ e) with hQ
  obtain ⟨p0, hp0F, hyp0, hzp0⟩ := hR y z
  have hxp0 : x ∈ p0 := by
    rcases hA p0 hp0F with h | h | h
    · exact h
    · exact absurd h hyp0
    · exact absurd h hzp0
  have hp0P : p0 ∈ P := by
    rw [hP, Finset.mem_filter]; exact ⟨hp0F, hxp0, hyp0, hzp0⟩
  have hQs : ∀ q ∈ Q, ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ q = {y, z, w} ∧ ∀ p ∈ P, w ∈ p := by
    intro q hq
    rw [hQ, Finset.mem_filter] at hq
    obtain ⟨hqF, hxq, hyq, hzq⟩ := hq
    obtain ⟨v, hvq, hvp⟩ := hI q hqF p0 hp0F
    have hvx : v ≠ x := by rintro rfl; exact hxq hvq
    have hvy : v ≠ y := by rintro rfl; exact hyp0 hvp
    have hvz : v ≠ z := by rintro rfl; exact hzp0 hvp
    have hqe : q = {y, z, v} := eq3 (h3 q hqF) hyq hzq hvq hyz (Ne.symm hvy) (Ne.symm hvz)
    refine ⟨v, hvx, hvy, hvz, hqe, ?_⟩
    intro p hp
    rw [hP, Finset.mem_filter] at hp
    obtain ⟨hpF, hxp, hyp, hzp⟩ := hp
    obtain ⟨u, huq, hup⟩ := hI q hqF p hpF
    rw [hqe] at huq
    simp only [Finset.mem_insert, Finset.mem_singleton] at huq
    rcases huq with rfl | rfl | rfl
    · exact absurd hup hyp
    · exact absurd hup hzp
    · exact hup
  have hPmem : ∀ p ∈ P, p ∈ F ∧ x ∈ p ∧ y ∉ p ∧ z ∉ p := by
    intro p hp
    rw [hP, Finset.mem_filter] at hp
    exact hp
  have hQ2 : Q.card ≤ 2 := by
    have hsub : Q ⊆ (p0.filter (fun v => v ≠ x)).image (fun w => ({y, z, w} : Finset (Fin n))) := by
      intro q hq
      obtain ⟨w, hwx, -, -, hqe, hwP⟩ := hQs q hq
      rw [Finset.mem_image]
      exact ⟨w, Finset.mem_filter.mpr ⟨hwP p0 hp0P, hwx⟩, hqe.symm⟩
    calc Q.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ ≤ 2 := filt2 (fun v => v ≠ x) (h3 p0 hp0F) hxp0 (by simp)
  by_cases h2 : ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2
  · obtain ⟨q1, hq1, q2, hq2, hne⟩ := h2
    obtain ⟨w1, hw1x, hw1y, hw1z, hq1e, hw1P⟩ := hQs q1 hq1
    obtain ⟨w2, hw2x, hw2y, hw2z, hq2e, hw2P⟩ := hQs q2 hq2
    have hw12 : w1 ≠ w2 := by
      rintro rfl
      exact hne (hq1e.trans hq2e.symm)
    have hsub : P ⊆ {({x, w1, w2} : Finset (Fin n))} := by
      intro p hp
      rw [Finset.mem_singleton]
      exact eq3 (h3 p (hPmem p hp).1) (hPmem p hp).2.1 (hw1P p hp) (hw2P p hp)
        (Ne.symm hw1x) (Ne.symm hw2x) hw12
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  · have hQ1 : Q.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      exact h2 ⟨a, ha, b, hb, hab⟩
    by_cases h1 : ∃ q, q ∈ Q
    · obtain ⟨q, hq⟩ := h1
      obtain ⟨w, hwx, hwy, hwz, hqe, hwP⟩ := hQs q hq
      obtain ⟨e, heF, hxe, hwe⟩ := hR x w
      have hsub : P ⊆ (e.filter (fun u => u ≠ y ∧ u ≠ z)).image
          (fun u => ({x, w, u} : Finset (Fin n))) := by
        intro p hp
        obtain ⟨hpF, hxp, hyp, hzp⟩ := hPmem p hp
        obtain ⟨u, hue, hup⟩ := hI e heF p hpF
        have hux : u ≠ x := by rintro rfl; exact hxe hue
        have huw : u ≠ w := by rintro rfl; exact hwe hue
        have huy : u ≠ y := by rintro rfl; exact hyp hup
        have huz : u ≠ z := by rintro rfl; exact hzp hup
        rw [Finset.mem_image]
        exact ⟨u, Finset.mem_filter.mpr ⟨hue, huy, huz⟩,
          (eq3 (h3 p hpF) hxp (hwP p hp) hup (Ne.symm hwx) (Ne.symm hux) (Ne.symm huw)).symm⟩
      have hc : (e.filter (fun u => u ≠ y ∧ u ≠ z)).card ≤ 2 := by
        rcases hA e heF with h | h | h
        · exact absurd h hxe
        · exact filt2 (fun u => u ≠ y ∧ u ≠ z) (h3 e heF) h (by simp)
        · exact filt2 (fun u => u ≠ y ∧ u ≠ z) (h3 e heF) h (by simp)
      have := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hc)
      omega
    · have hQ0 : Q.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        exact h1 ⟨q, hq⟩
      have hQe : ∀ e ∈ F, x ∉ e → y ∈ e → z ∈ e → False := by
        intro e he hxe hye hze
        exact h1 ⟨e, by rw [hQ, Finset.mem_filter]; exact ⟨he, hxe, hye, hze⟩⟩
      obtain ⟨ny, hnyF, hxny, hzny⟩ := hR x z
      have hyny : y ∈ ny := by
        rcases hA ny hnyF with h | h | h
        · exact absurd h hxny
        · exact h
        · exact absurd h hzny
      obtain ⟨nz, hnzF, hxnz, hynz⟩ := hR x y
      have hznz : z ∈ nz := by
        rcases hA nz hnzF with h | h | h
        · exact absurd h hxnz
        · exact absurd h hynz
        · exact h
      obtain ⟨c, hcny, hcnz⟩ := hI ny hnyF nz hnzF
      have hcx : c ≠ x := by rintro rfl; exact hxny hcny
      have hcy : c ≠ y := by rintro rfl; exact hynz hcnz
      have hcz : c ≠ z := by rintro rfl; exact hzny hcny
      obtain ⟨a, hay, hac, hnye⟩ := third (h3 ny hnyF) hyny hcny (Ne.symm hcy)
      obtain ⟨b, hbz, hbc, hnze⟩ := third (h3 nz hnzF) hznz hcnz (Ne.symm hcz)
      have hany : a ∈ ny := by rw [hnye]; simp
      have hbnz : b ∈ nz := by rw [hnze]; simp
      have hax : a ≠ x := by rintro rfl; exact hxny hany
      have haz : a ≠ z := by rintro rfl; exact hzny hany
      have hbx : b ≠ x := by rintro rfl; exact hxnz hbnz
      have hby : b ≠ y := by rintro rfl; exact hynz hbnz
      -- every p in P contains c or a (meets ny)
      have hPca : ∀ p ∈ P, c ∈ p ∨ a ∈ p := by
        intro p hp
        obtain ⟨hpF, hxp, hyp, hzp⟩ := hPmem p hp
        obtain ⟨u, hu1, hu2⟩ := hI ny hnyF p hpF
        rw [hnye] at hu1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
        rcases hu1 with rfl | rfl | rfl
        · exact absurd hu2 hyp
        · exact Or.inl hu2
        · exact Or.inr hu2
      have hPcb : ∀ p ∈ P, c ∈ p ∨ b ∈ p := by
        intro p hp
        obtain ⟨hpF, hxp, hyp, hzp⟩ := hPmem p hp
        obtain ⟨u, hu1, hu2⟩ := hI nz hnzF p hpF
        rw [hnze] at hu1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
        rcases hu1 with rfl | rfl | rfl
        · exact absurd hu2 hzp
        · exact Or.inl hu2
        · exact Or.inr hu2
      -- generic: if p ∈ P contains v and e avoids x, v then p = {x, v, u} with u in e outside A
      have hgen : ∀ p ∈ P, ∀ v : Fin n, ∀ e ∈ F, v ∈ p → v ≠ x → x ∉ e → v ∉ e →
          ∃ u, u ∈ e ∧ u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ u ∈ p ∧ p = {x, v, u} := by
        intro p hp v e heF hvp hvx hxe hve
        obtain ⟨hpF, hxp, hyp, hzp⟩ := hPmem p hp
        obtain ⟨u, hue, hup⟩ := hI e heF p hpF
        have hux : u ≠ x := by rintro rfl; exact hxe hue
        have huv : u ≠ v := by rintro rfl; exact hve hue
        have huy : u ≠ y := by rintro rfl; exact hyp hup
        have huz : u ≠ z := by rintro rfl; exact hzp hup
        exact ⟨u, hue, hux, huy, huz, hup,
          eq3 (h3 p hpF) hxp hvp hup (Ne.symm hvx) (Ne.symm hux) (Ne.symm huv)⟩
      have hfA : ∀ e ∈ F, x ∉ e →
          (e.filter (fun u => u ≠ x ∧ u ≠ y ∧ u ≠ z)).card ≤ 2 := by
        intro e heF hxe
        rcases hA e heF with h | h | h
        · exact absurd h hxe
        · exact filt2 _ (h3 e heF) h (by simp)
        · exact filt2 _ (h3 e heF) h (by simp)
      obtain ⟨nc, hncF, hxnc, hcnc⟩ := hR x c
      by_cases hab : a = b
      · subst hab
        obtain ⟨na, hnaF, hxna, hana⟩ := hR x a
        -- a ∈ nc
        have hanc : a ∈ nc := by
          by_cases hync : y ∈ nc
          · have hznc : z ∉ nc := fun h => hQe nc hncF hxnc hync h
            obtain ⟨u, hu1, hu2⟩ := hI nz hnzF nc hncF
            rw [hnze] at hu1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
            rcases hu1 with rfl | rfl | rfl
            · exact absurd hu2 hznc
            · exact absurd hu2 hcnc
            · exact hu2
          · obtain ⟨u, hu1, hu2⟩ := hI ny hnyF nc hncF
            rw [hnye] at hu1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
            rcases hu1 with rfl | rfl | rfl
            · exact absurd hu2 hync
            · exact absurd hu2 hcnc
            · exact hu2
        have hsub : P ⊆ (na.filter (fun u => u ≠ x ∧ u ≠ y ∧ u ≠ z)).image
            (fun u => ({x, a, u} : Finset (Fin n))) ∪
            (nc.filter (fun u => u ≠ a ∧ u ≠ y ∧ u ≠ z)).image
            (fun u => ({x, c, u} : Finset (Fin n))) := by
          intro p hp
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
          by_cases hap : a ∈ p
          · obtain ⟨u, hu, hux, huy, huz, -, hpe⟩ := hgen p hp a na hnaF hap hax hxna hana
            exact Or.inl ⟨u, Finset.mem_filter.mpr ⟨hu, hux, huy, huz⟩, hpe.symm⟩
          · have hcp : c ∈ p := by
              rcases hPca p hp with h | h
              · exact h
              · exact absurd h hap
            obtain ⟨u, hu, hux, huy, huz, hup, hpe⟩ := hgen p hp c nc hncF hcp hcx hxnc hcnc
            have hua : u ≠ a := by rintro rfl; exact hap hup
            exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨hu, hua, huy, huz⟩, hpe.symm⟩
        have hc1 := hfA na hnaF hxna
        have hc2 : (nc.filter (fun u => u ≠ a ∧ u ≠ y ∧ u ≠ z)).card ≤ 1 := by
          rcases hA nc hncF with h | h | h
          · exact absurd h hxnc
          · exact filt1 _ (h3 nc hncF) h hanc (Ne.symm hay) (by simp) (by simp)
          · exact filt1 _ (h3 nc hncF) h hanc (Ne.symm haz) (by simp) (by simp)
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have := (Finset.card_image_le (s := na.filter (fun u => u ≠ x ∧ u ≠ y ∧ u ≠ z))
          (f := fun u => ({x, a, u} : Finset (Fin n))))
        have := (Finset.card_image_le (s := nc.filter (fun u => u ≠ a ∧ u ≠ y ∧ u ≠ z))
          (f := fun u => ({x, c, u} : Finset (Fin n))))
        omega
      · have hsub : P ⊆ (nc.filter (fun u => u ≠ x ∧ u ≠ y ∧ u ≠ z)).image
            (fun u => ({x, c, u} : Finset (Fin n))) ∪ {({x, a, b} : Finset (Fin n))} := by
          intro p hp
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
          by_cases hcp : c ∈ p
          · obtain ⟨u, hu, hux, huy, huz, -, hpe⟩ := hgen p hp c nc hncF hcp hcx hxnc hcnc
            exact Or.inl ⟨u, Finset.mem_filter.mpr ⟨hu, hux, huy, huz⟩, hpe.symm⟩
          · have hap : a ∈ p := by
              rcases hPca p hp with h | h
              · exact absurd h hcp
              · exact h
            have hbp : b ∈ p := by
              rcases hPcb p hp with h | h
              · exact absurd h hcp
              · exact h
            exact Or.inr (eq3 (h3 p (hPmem p hp).1) (hPmem p hp).2.1 hap hbp
              (Ne.symm hax) (Ne.symm hbx) hab)
        have hc1 := hfA nc hncF hxnc
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have := (Finset.card_image_le (s := nc.filter (fun u => u ≠ x ∧ u ≠ y ∧ u ≠ z))
          (f := fun u => ({x, c, u} : Finset (Fin n))))
        rw [Finset.card_singleton] at *
        omega

end OMA.Sol_arxiv_2503_08406_R1_H1

open OMA.S_arxiv_2503_08406 in
theorem OMA.solution : OMA.R_arxiv_2503_08406_R1.H1 := by
  intro n edges _hn h3 hI0 _hmatch hres
  have hR0 : ∀ D : Finset (Fin n), D.card ≤ 2 → ∃ e ∈ edges, Disjoint e D := by
    intro D hD
    obtain ⟨m, ⟨hmsub, -⟩, hmc, hmd⟩ := hres D hD
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hmc
    exact ⟨e, hmsub (Finset.mem_singleton_self e), hmd e (Finset.mem_singleton_self e)⟩
  have hI : ∀ e ∈ edges, ∀ f ∈ edges, ∃ v, v ∈ e ∧ v ∈ f := by
    intro e he f hf
    obtain ⟨v, h1, h2⟩ := Finset.not_disjoint_iff.mp (hI0 e he f hf)
    exact ⟨v, h1, h2⟩
  have hR : ∀ u v : Fin n, ∃ e ∈ edges, u ∉ e ∧ v ∉ e := by
    intro u v
    obtain ⟨e, he, hd⟩ := hR0 {u, v} ((Finset.card_insert_le _ _).trans (by simp))
    exact ⟨e, he, fun h => Finset.disjoint_left.mp hd h (by simp),
      fun h => Finset.disjoint_left.mp hd h (by simp)⟩
  obtain ⟨A, hAF, -⟩ := hR0 ∅ (by simp)
  obtain ⟨x, y, z, hxy, hxz, hyz, hAe⟩ := Finset.card_eq_three.mp (h3 A hAF)
  have hA : ∀ e ∈ edges, x ∈ e ∨ y ∈ e ∨ z ∈ e := by
    intro e he
    obtain ⟨v, hv1, hv2⟩ := hI e he A hAF
    rw [hAe] at hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
    rcases hv2 with rfl | rfl | rfl
    · exact Or.inl hv1
    · exact Or.inr (Or.inl hv1)
    · exact Or.inr (Or.inr hv1)
  have kx := OMA.Sol_arxiv_2503_08406_R1_H1.key edges h3 hI hR x y z hxy hxz hyz hA
  have ky := OMA.Sol_arxiv_2503_08406_R1_H1.key edges h3 hI hR y x z (Ne.symm hxy) hyz hxz
    (by
      intro e he
      rcases hA e he with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h))
  have kz := OMA.Sol_arxiv_2503_08406_R1_H1.key edges h3 hI hR z x y (Ne.symm hxz)
    (Ne.symm hyz) hxy
    (by
      intro e he
      rcases hA e he with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h)
  have hcov : edges ⊆ {A} ∪
      (edges.filter (fun e => x ∈ e ∧ y ∉ e ∧ z ∉ e) ∪
        edges.filter (fun e => x ∉ e ∧ y ∈ e ∧ z ∈ e)) ∪
      (edges.filter (fun e => y ∈ e ∧ x ∉ e ∧ z ∉ e) ∪
        edges.filter (fun e => y ∉ e ∧ x ∈ e ∧ z ∈ e)) ∪
      (edges.filter (fun e => z ∈ e ∧ x ∉ e ∧ y ∉ e) ∪
        edges.filter (fun e => z ∉ e ∧ x ∈ e ∧ y ∈ e)) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    by_cases hx : x ∈ e <;> by_cases hy : y ∈ e <;> by_cases hz : z ∈ e
    · left; left; left
      rw [hAe]
      exact OMA.Sol_arxiv_2503_08406_R1_H1.eq3 (h3 e he) hx hy hz hxy hxz hyz
    all_goals simp [he, hx, hy, hz]
    exfalso
    rcases hA e he with h | h | h
    · exact hx h
    · exact hy h
    · exact hz h
  have hc := Finset.card_le_card hcov
  have u1 := Finset.card_union_le ({A} ∪
      (edges.filter (fun e => x ∈ e ∧ y ∉ e ∧ z ∉ e) ∪
        edges.filter (fun e => x ∉ e ∧ y ∈ e ∧ z ∈ e)) ∪
      (edges.filter (fun e => y ∈ e ∧ x ∉ e ∧ z ∉ e) ∪
        edges.filter (fun e => y ∉ e ∧ x ∈ e ∧ z ∈ e)))
      (edges.filter (fun e => z ∈ e ∧ x ∉ e ∧ y ∉ e) ∪
        edges.filter (fun e => z ∉ e ∧ x ∈ e ∧ y ∈ e))
  have u2 := Finset.card_union_le ({A} ∪
      (edges.filter (fun e => x ∈ e ∧ y ∉ e ∧ z ∉ e) ∪
        edges.filter (fun e => x ∉ e ∧ y ∈ e ∧ z ∈ e)))
      (edges.filter (fun e => y ∈ e ∧ x ∉ e ∧ z ∉ e) ∪
        edges.filter (fun e => y ∉ e ∧ x ∈ e ∧ z ∈ e))
  have u3 := Finset.card_union_le ({A} : Finset (Finset (Fin n)))
      (edges.filter (fun e => x ∈ e ∧ y ∉ e ∧ z ∉ e) ∪
        edges.filter (fun e => x ∉ e ∧ y ∈ e ∧ z ∈ e))
  have u4 := Finset.card_union_le (edges.filter (fun e => x ∈ e ∧ y ∉ e ∧ z ∉ e))
        (edges.filter (fun e => x ∉ e ∧ y ∈ e ∧ z ∈ e))
  have u5 := Finset.card_union_le (edges.filter (fun e => y ∈ e ∧ x ∉ e ∧ z ∉ e))
        (edges.filter (fun e => y ∉ e ∧ x ∈ e ∧ z ∈ e))
  have u6 := Finset.card_union_le (edges.filter (fun e => z ∈ e ∧ x ∉ e ∧ y ∉ e))
        (edges.filter (fun e => z ∉ e ∧ x ∈ e ∧ y ∈ e))
  rw [Finset.card_singleton] at u3
  have h53 : (5 : ℕ).choose 3 = 10 := by decide
  rw [h53]
  omega
