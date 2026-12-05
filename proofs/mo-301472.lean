import OMAStatements.S_mo_301472

open Finset

namespace OMA.P301472

variable {N : ℕ}

/-- `m` restricted to the point set `s` is a noncrossing perfect matching of `s`. -/
def NCMOn (s : Finset (Fin N)) (m : Fin N → Fin N) : Prop :=
  (∀ x ∈ s, m x ∈ s ∧ m x ≠ x ∧ m (m x) = x) ∧
    (∀ a ∈ s, ∀ c ∈ s, a < c → c < m a → ¬ m a < m c)

/-- On `s`, the smaller endpoints of the arcs of `m` are exactly the points of `U`. -/
def OpensOn (s : Finset (Fin N)) (m : Fin N → Fin N) (U : Finset (Fin N)) : Prop :=
  ∀ x ∈ s, (x ∈ U ↔ x < m x)

/-- Ballot condition: every prefix has at least as many points of `U` as of `s \ U`, with
equality overall. -/
def Ballot (s U : Finset (Fin N)) : Prop :=
  U ⊆ s ∧ (∀ k : Fin N, ((s \ U).filter (· ≤ k)).card ≤ (U.filter (· ≤ k)).card) ∧
    U.card = (s \ U).card

lemma gap {s : Finset (Fin N)} {m : Fin N → Fin N} {U : Finset (Fin N)} (hm : NCMOn s m)
    (hU : OpensOn s m U) {c : Fin N} (hc : c ∈ s) (hcU : c ∉ U)
    (hmin : ∀ x ∈ s, x ∉ U → c ≤ x) :
    m c < c ∧ ∀ p ∈ s, m c < p → p < c → False := by
  have hmc := hm.1 c hc
  have h1 : m c < c := by
    rcases lt_or_gt_of_ne hmc.2.1 with h | h
    · exact h
    · exact absurd ((hU c hc).2 h) hcU
  refine ⟨h1, fun p hp hlo hhi => ?_⟩
  have hpU : p ∈ U := by
    by_contra hpU; exact absurd (hmin p hp hpU) (not_le.2 hhi)
  have hpm : p < m p := (hU p hp).1 hpU
  have hmp := hm.1 p hp
  have hne : m p ≠ c := by
    intro h
    have h2 := hmp.2.2
    rw [h] at h2
    exact absurd h2 (ne_of_lt hlo)
  rcases lt_or_gt_of_ne hne with h | h
  · have hmpU : m p ∉ U := by
      intro hh
      have h3 := (hU (m p) hmp.1).1 hh
      rw [hmp.2.2] at h3
      exact absurd h3 (not_lt.2 hpm.le)
    exact absurd (hmin (m p) hmp.1 hmpU) (not_le.2 h)
  · exact hm.2 (m c) hmc.1 p hp hlo (by rw [hmc.2.2]; exact hhi) (by rw [hmc.2.2]; exact h)

lemma restrict {s : Finset (Fin N)} {m : Fin N → Fin N} (hm : NCMOn s m) {c : Fin N}
    (hc : c ∈ s) : NCMOn ((s.erase (m c)).erase c) m := by
  have hmc := hm.1 c hc
  refine ⟨fun x hx => ?_, fun a ha d hd =>
    hm.2 a (mem_of_mem_erase (mem_of_mem_erase ha)) d (mem_of_mem_erase (mem_of_mem_erase hd))⟩
  simp only [mem_erase] at hx ⊢
  obtain ⟨hxc, hxmc, hxs⟩ := hx
  have hmx := hm.1 x hxs
  refine ⟨⟨fun h => ?_, fun h => ?_, hmx.1⟩, hmx.2.1, hmx.2.2⟩
  · apply hxmc; rw [← hmx.2.2, h]
  · apply hxc; rw [← hmx.2.2, h, hmc.2.2]

lemma closer_nonempty {s : Finset (Fin N)} {m : Fin N → Fin N} {U : Finset (Fin N)}
    (hm : NCMOn s m) (hU : OpensOn s m U) (hne : s.Nonempty) : (s.filter (· ∉ U)).Nonempty := by
  obtain ⟨x0, hx0⟩ := hne
  by_cases h : x0 ∈ U
  · refine ⟨m x0, mem_filter.2 ⟨(hm.1 x0 hx0).1, ?_⟩⟩
    intro hh
    have h2 := (hU _ (hm.1 x0 hx0).1).1 hh
    rw [(hm.1 x0 hx0).2.2] at h2
    exact absurd ((hU x0 hx0).1 h) (not_lt.2 h2.le)
  · exact ⟨x0, mem_filter.2 ⟨hx0, h⟩⟩

theorem uniq : ∀ n, ∀ (s : Finset (Fin N)), s.card = n → ∀ (U : Finset (Fin N))
    (m m' : Fin N → Fin N), NCMOn s m → NCMOn s m' → OpensOn s m U → OpensOn s m' U →
    ∀ x ∈ s, m x = m' x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs U m m' hm hm' hU hU'
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hcl := closer_nonempty hm hU hne
  set c := (s.filter (· ∉ U)).min' hcl with hcdef
  have hcmem := mem_filter.1 ((s.filter (· ∉ U)).min'_mem hcl)
  rw [← hcdef] at hcmem
  have hmin : ∀ x ∈ s, x ∉ U → c ≤ x := fun x hx hxU => min'_le _ _ (mem_filter.2 ⟨hx, hxU⟩)
  obtain ⟨g1, g2⟩ := gap hm hU hcmem.1 hcmem.2 hmin
  obtain ⟨g1', g2'⟩ := gap hm' hU' hcmem.1 hcmem.2 hmin
  have hmc : m c = m' c := by
    rcases lt_trichotomy (m c) (m' c) with h | h | h
    · exact (g2 (m' c) (hm'.1 c hcmem.1).1 h g1').elim
    · exact h
    · exact (g2' (m c) (hm.1 c hcmem.1).1 h g1).elim
  have hr := restrict hm hcmem.1
  have hr' := restrict hm' hcmem.1
  rw [← hmc] at hr'
  have hcard : ((s.erase (m c)).erase c).card < n := by
    have hc1 : c ∈ s.erase (m c) := mem_erase.2 ⟨(hm.1 c hcmem.1).2.1.symm, hcmem.1⟩
    rw [card_erase_of_mem hc1, card_erase_of_mem (hm.1 c hcmem.1).1]
    have := card_pos.2 hne
    omega
  have key := ih _ hcard _ rfl U m m' hr hr' (fun x hx => hU x (mem_of_mem_erase (mem_of_mem_erase hx)))
    (fun x hx => hU' x (mem_of_mem_erase (mem_of_mem_erase hx)))
  intro x hx
  by_cases hxc : x = c
  · rw [hxc, hmc]
  by_cases hxmc : x = m c
  · rw [hxmc, (hm.1 c hcmem.1).2.2, hmc, (hm'.1 c hcmem.1).2.2]
  exact key x (mem_erase.2 ⟨hxc, mem_erase.2 ⟨hxmc, hx⟩⟩)

theorem exist : ∀ n, ∀ (s U : Finset (Fin N)), s.card = n → Ballot s U →
    ∃ m : Fin N → Fin N, NCMOn s m ∧ OpensOn s m U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s U hs hB
  obtain ⟨hUs, hpre, hcard⟩ := hB
  rcases (s \ U).eq_empty_or_nonempty with he | hcl
  · have hU0 : U = ∅ := by rw [he, card_empty] at hcard; exact card_eq_zero.1 hcard
    have hs0 : s = ∅ := by rw [hU0, sdiff_empty] at he; exact he
    subst hs0; subst hU0
    exact ⟨id, ⟨by simp, by simp⟩, by simp [OpensOn]⟩
  set c := (s \ U).min' hcl with hcdef
  have hcmem : c ∈ s ∧ c ∉ U := mem_sdiff.1 ((s \ U).min'_mem hcl)
  have hmin : ∀ x ∈ s, x ∉ U → c ≤ x := fun x hx hxU => min'_le _ _ (mem_sdiff.2 ⟨hx, hxU⟩)
  have hlow : (s.filter (· < c)).Nonempty := by
    have h1 := hpre c
    have h2 : 0 < ((s \ U).filter (· ≤ c)).card :=
      card_pos.2 ⟨c, mem_filter.2 ⟨mem_sdiff.2 hcmem, le_refl _⟩⟩
    obtain ⟨u, hu⟩ := card_pos.1 (lt_of_lt_of_le h2 h1)
    have hu' := mem_filter.1 hu
    refine ⟨u, mem_filter.2 ⟨hUs hu'.1, lt_of_le_of_ne hu'.2 ?_⟩⟩
    rintro rfl; exact hcmem.2 hu'.1
  set o := (s.filter (· < c)).max' hlow with hodef
  have homem : o ∈ s ∧ o < c := mem_filter.1 ((s.filter (· < c)).max'_mem hlow)
  have hmax : ∀ x ∈ s, x < c → x ≤ o := fun x hx hxc => le_max' _ _ (mem_filter.2 ⟨hx, hxc⟩)
  have hoU : o ∈ U := by
    by_contra h; exact absurd (hmin o homem.1 h) (not_le.2 homem.2)
  have hoc : o ≠ c := ne_of_lt homem.2
  have hsd : (s.erase o).erase c \ U.erase o = (s \ U).erase c := by
    ext x
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h3, fun h => h4 ⟨h2, h⟩⟩
    · rintro ⟨h1, h3, h4⟩
      exact ⟨⟨h1, fun h => h4 (h ▸ hoU), h3⟩, fun h => h4 h.2⟩
  have hB' : Ballot ((s.erase o).erase c) (U.erase o) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hxo, hxU⟩ := mem_erase.1 hx
      exact mem_erase.2 ⟨fun h => hcmem.2 (h ▸ hxU), mem_erase.2 ⟨hxo, hUs hxU⟩⟩
    · intro k
      rw [hsd, filter_erase, filter_erase, card_erase_eq_ite, card_erase_eq_ite]
      have hk := hpre k
      split_ifs with h1 h2 h2
      · omega
      · exfalso
        have := (mem_filter.1 h1).2
        exact h2 (mem_filter.2 ⟨hoU, le_trans homem.2.le this⟩)
      · have h0 : ((s \ U).filter (· ≤ k)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro x hx hxk
          have hx' := mem_sdiff.1 hx
          exact h1 (mem_filter.2 ⟨mem_sdiff.2 hcmem, le_trans (hmin x hx'.1 hx'.2) hxk⟩)
        omega
      · omega
    · rw [hsd, card_erase_of_mem hoU, card_erase_of_mem (mem_sdiff.2 hcmem), hcard]
  have hc1 : c ∈ s.erase o := mem_erase.2 ⟨hoc.symm, hcmem.1⟩
  have hs' : ((s.erase o).erase c).card < n := by
    rw [card_erase_of_mem hc1, card_erase_of_mem homem.1]
    have := card_pos.2 ⟨c, hcmem.1⟩
    omega
  obtain ⟨m', hm', hU'⟩ := ih _ hs' _ (U.erase o) rfl hB'
  have mem' : ∀ x, x ∈ (s.erase o).erase c ↔ x ≠ c ∧ x ≠ o ∧ x ∈ s := by
    intro x; simp only [mem_erase]
  let m : Fin N → Fin N := fun x => if x = o then c else if x = c then o else m' x
  have hmo : m o = c := by simp [m]
  have hmc : m c = o := by simp [m, hoc.symm]
  have hmx : ∀ x, x ≠ o → x ≠ c → m x = m' x := by
    intro x h1 h2; simp [m, h1, h2]
  have hm'x : ∀ x, x ≠ c → x ≠ o → x ∈ s → m' x ≠ c ∧ m' x ≠ o ∧ m' x ∈ s ∧ m' x ≠ x ∧
      m' (m' x) = x := by
    intro x h1 h2 h3
    have := hm'.1 x ((mem' x).2 ⟨h1, h2, h3⟩)
    exact ⟨((mem' _).1 this.1).1, ((mem' _).1 this.1).2.1, ((mem' _).1 this.1).2.2, this.2.1,
      this.2.2⟩
  refine ⟨m, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    by_cases hxo : x = o
    · subst hxo; rw [hmo, hmc]; exact ⟨hcmem.1, hoc.symm, rfl⟩
    by_cases hxc : x = c
    · subst hxc; rw [hmc, hmo]; exact ⟨homem.1, hoc, rfl⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hm'x x hxc hxo hx
    rw [hmx x hxo hxc, hmx _ a2 a1, a5]
    exact ⟨a3, a4, rfl⟩
  · intro a ha d hd had hdm hmm
    by_cases hao : a = o
    · subst hao; rw [hmo] at hdm
      exact absurd (hmax d hd hdm) (not_le.2 had)
    by_cases hac : a = c
    · subst hac; rw [hmc] at hdm
      exact absurd (lt_trans had hdm) (not_lt.2 homem.2.le)
    rw [hmx a hao hac] at hdm hmm
    obtain ⟨a1, a2, a3, _, _⟩ := hm'x a hac hao ha
    by_cases hdo : d = o
    · subst hdo; rw [hmo] at hmm
      exact absurd (hmax _ a3 hmm) (not_le.2 hdm)
    by_cases hdc : d = c
    · subst hdc; rw [hmc] at hmm
      exact absurd (lt_trans hdm hmm) (not_lt.2 homem.2.le)
    rw [hmx d hdo hdc] at hmm
    exact hm'.2 a ((mem' a).2 ⟨hac, hao, ha⟩) d ((mem' d).2 ⟨hdc, hdo, hd⟩) had hdm hmm
  · intro x hx
    by_cases hxo : x = o
    · subst hxo; rw [hmo]; exact ⟨fun _ => homem.2, fun _ => hoU⟩
    by_cases hxc : x = c
    · subst hxc; rw [hmc]
      exact ⟨fun h => absurd h hcmem.2, fun h => absurd h (not_lt.2 homem.2.le)⟩
    rw [hmx x hxo hxc, ← hU' x ((mem' x).2 ⟨hxc, hxo, hx⟩), mem_erase]
    exact ⟨fun h => ⟨hxo, h⟩, fun h => h.2⟩


open OMA.S_mo_301472 in
lemma rows {b : ℕ} (T : SYT b) (i : Fin (2 * b)) :
    (∃ j, T.entry (1, j) = i) ↔ ¬ ∃ j, T.entry (0, j) = i := by
  constructor
  · rintro ⟨j, hj⟩ ⟨j', hj'⟩
    have := T.entry.injective (hj.trans hj'.symm)
    simp at this
  · intro h
    obtain ⟨⟨r, j⟩, hp⟩ : ∃ p, T.entry.symm i = p := ⟨_, rfl⟩
    have hi : T.entry (r, j) = i := by rw [← hp]; simp
    fin_cases r
    · exact absurd ⟨j, hi⟩ h
    · exact ⟨j, hi⟩

open OMA.S_mo_301472 in
/-- The first row of a tableau satisfies the ballot condition. -/
lemma syt_ballot {b : ℕ} (T : SYT b) :
    Ballot univ (univ.filter (fun i : Fin (2 * b) => ∃ j, T.entry (0, j) = i)) := by
  classical
  set U := univ.filter (fun i : Fin (2 * b) => ∃ j, T.entry (0, j) = i) with hUdef
  have hcl : ∀ c, c ∉ U → T.entry (1, (T.entry.symm c).2) = c := by
    intro c hc
    have h1 : ¬ ∃ j, T.entry (0, j) = c := by simpa [U] using hc
    obtain ⟨j, hj⟩ := (rows T c).2 h1
    rw [← hj]; simp
  have hU : U.card = b := by
    have : U = univ.image (fun j => T.entry (0, j)) := by
      ext i; simp [U]
    rw [this, card_image_of_injective _ (fun j j' h => by simpa using T.entry.injective h)]
    simp
  refine ⟨subset_univ _, fun k => ?_, ?_⟩
  · apply card_le_card_of_injOn (fun c => T.entry (0, (T.entry.symm c).2))
    · intro c hc
      have hc' := mem_filter.1 hc
      have hcU := (mem_sdiff.1 hc'.1).2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, _, rfl⟩, ?_⟩
      have := T.col_lt (T.entry.symm c).2
      rw [hcl c hcU] at this
      exact le_trans this.le hc'.2
    · intro c hc c' hc' h
      have hc1 := (mem_sdiff.1 (mem_filter.1 hc).1).2
      have hc1' := (mem_sdiff.1 (mem_filter.1 hc').1).2
      have h2 : (T.entry.symm c).2 = (T.entry.symm c').2 := by
        simpa using T.entry.injective h
      rw [← hcl c hc1, ← hcl c' hc1', h2]
  · rw [card_univ_sdiff, hU, Fintype.card_fin]; omega

/-- The smaller endpoints of a perfect matching satisfy the ballot condition. -/
lemma pm_ballot {b : ℕ} (m : Equiv.Perm (Fin (2 * b)))
    (hm : OMA.S_mo_301472.IsPerfectMatching m) :
    Ballot univ (univ.filter (fun i : Fin (2 * b) => i < m i)) := by
  have hcl : ∀ c, c ∉ univ.filter (fun i : Fin (2 * b) => i < m i) → m c < c := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and, not_lt] at hc
    exact lt_of_le_of_ne hc (hm c).1
  have hop : ∀ c, m c < c → m c ∈ univ.filter (fun i : Fin (2 * b) => i < m i) := by
    intro c hc; simp only [mem_filter, mem_univ, true_and]; rw [(hm c).2]; exact hc
  refine ⟨subset_univ _, fun k => ?_, ?_⟩
  · apply card_le_card_of_injOn m
    · intro c hc
      have hc' := mem_filter.1 hc
      have h1 := hcl c (mem_sdiff.1 hc'.1).2
      exact mem_filter.2 ⟨hop c h1, le_trans h1.le hc'.2⟩
    · intro c _ c' _ h; exact m.injective h
  · apply le_antisymm
    · apply card_le_card_of_injOn m
      · intro c hc
        have hc' : c < m c := (mem_filter.1 hc).2
        refine mem_sdiff.2 ⟨mem_univ _, ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_lt]
        rw [(hm c).2]; exact hc'.le
      · intro c _ c' _ h; exact m.injective h
    · apply card_le_card_of_injOn m
      · intro c hc
        exact hop c (hcl c (mem_sdiff.1 hc).2)
      · intro c _ c' _ h; exact m.injective h

open OMA.S_mo_301472 in
/-- A ballot set is the first row of a tableau. -/
lemma ballot_syt {b : ℕ} (U : Finset (Fin (2 * b))) (hB : Ballot univ U) :
    ∃ T : SYT b, (∀ i, (∃ j, T.entry (0, j) = i) ↔ i ∈ U) ∧
      (∀ i, (∃ j, T.entry (1, j) = i) ↔ i ∉ U) := by
  classical
  obtain ⟨_, hpre, hcard⟩ := hB
  have h2 : (univ \ U).card = 2 * b - U.card := by rw [card_univ_sdiff, Fintype.card_fin]
  have h0 : U.card = b := by omega
  have h1 : (univ \ U).card = b := by omega
  set e0 := U.orderEmbOfFin h0
  set e1 := (univ \ U).orderEmbOfFin h1
  have r0 : ∀ i, (∃ j, e0 j = i) ↔ i ∈ U := by
    intro i
    constructor
    · rintro ⟨j, rfl⟩; exact U.orderEmbOfFin_mem h0 j
    · intro hi
      have h := Finset.range_orderEmbOfFin U h0
      have h' : i ∈ Set.range (U.orderEmbOfFin h0) := by rw [h]; exact hi
      exact h'
  have r1 : ∀ i, (∃ j, e1 j = i) ↔ i ∉ U := by
    intro i
    constructor
    · rintro ⟨j, rfl⟩; exact (mem_sdiff.1 ((univ \ U).orderEmbOfFin_mem h1 j)).2
    · intro hi
      have h := Finset.range_orderEmbOfFin (univ \ U) h1
      have h' : i ∈ Set.range ((univ \ U).orderEmbOfFin h1) := by
        rw [h]; exact mem_sdiff.2 ⟨mem_univ _, hi⟩
      exact h'
  let f : Fin 2 × Fin b → Fin (2 * b) := fun p => if p.1 = 0 then e0 p.2 else e1 p.2
  have hinj : Function.Injective f := by
    rintro ⟨r, j⟩ ⟨r', j'⟩ h
    fin_cases r <;> fin_cases r' <;> simp [f] at h ⊢
    · exact h
    · exact ((r1 _).1 ⟨j', h.symm⟩) ((r0 _).1 ⟨j, rfl⟩)
    · exact ((r1 _).1 ⟨j, h⟩) ((r0 _).1 ⟨j', rfl⟩)
    · exact h
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp⟩
  have hcol : ∀ j, e0 j < e1 j := by
    intro j
    by_contra hlt
    have hle : e1 j ≤ e0 j := not_lt.1 hlt
    have hk := hpre (e1 j)
    have hA : ((Iic j).map e1.toEmbedding) ⊆ (univ \ U).filter (· ≤ e1 j) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      refine mem_filter.2 ⟨(r1 _).1 ⟨i, rfl⟩ |> fun h => mem_sdiff.2 ⟨mem_univ _, h⟩, ?_⟩
      exact e1.monotone (mem_Iic.1 hi)
    have hB' : U.filter (· ≤ e1 j) ⊆ (Iio j).map e0.toEmbedding := by
      intro x hx
      obtain ⟨hxU, hxk⟩ := mem_filter.1 hx
      obtain ⟨i, rfl⟩ := (r0 x).2 hxU
      refine mem_map.2 ⟨i, mem_Iio.2 ?_, rfl⟩
      have h3 : e0 i < e0 j := by
        refine lt_of_le_of_ne (le_trans hxk hle) ?_
        intro h
        rw [h] at hxk
        have := le_antisymm hxk hle
        exact ((r1 _).1 ⟨j, this.symm⟩) ((r0 _).1 ⟨j, rfl⟩)
      exact e0.lt_iff_lt.1 h3
    have c1 := card_le_card hA
    have c2 := card_le_card hB'
    rw [card_map, Fin.card_Iic] at c1
    rw [card_map, Fin.card_Iio] at c2
    omega
  refine ⟨⟨Equiv.ofBijective f hbij, ?_, ?_⟩, ?_, ?_⟩
  · intro r j k hjk
    fin_cases r <;> simp [f, hjk]
  · intro j; simpa [f] using hcol j
  · intro i; simpa [f] using r0 i
  · intro i; simpa [f] using r1 i

open OMA.S_mo_301472 in
/-- A tableau is determined by the sets of entries of its rows. -/
lemma syt_ext {b : ℕ} (T T' : SYT b)
    (h0 : ∀ i, (∃ j, T.entry (0, j) = i) ↔ (∃ j, T'.entry (0, j) = i))
    (h1 : ∀ i, (∃ j, T.entry (1, j) = i) ↔ (∃ j, T'.entry (1, j) = i)) : T = T' := by
  have hrow : ∀ r : Fin 2, (fun j => T.entry (r, j)) = (fun j => T'.entry (r, j)) := by
    intro r
    have hm : StrictMono (fun j => T.entry (r, j)) := fun j k h => T.row_lt r j k h
    have hm' : StrictMono (fun j => T'.entry (r, j)) := fun j k h => T'.row_lt r j k h
    apply (hm.range_inj hm').1
    ext i
    simp only [Set.mem_range]
    fin_cases r
    · exact h0 i
    · exact h1 i
  have he : T.entry = T'.entry := by
    ext ⟨r, j⟩
    exact congrArg Fin.val (congrFun (hrow r) j)
  cases T; cases T'
  simp only at he
  subst he
  rfl

end OMA.P301472

open OMA.P301472 OMA.S_mo_301472

theorem OMA.solution : type_of% @OMA.S_mo_301472.main := by
  intro b
  classical
  constructor
  · intro m hpm hnc
    obtain ⟨T, hT0, hT1⟩ := ballot_syt _ (pm_ballot m hpm)
    have hc : Corresponds m T := by
      intro i
      refine ⟨by rw [hT0]; simp, ?_⟩
      rw [hT1]
      simp only [mem_filter, mem_univ, true_and, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h (hpm i).1, fun h => h.le⟩
    refine ⟨T, hc, fun T' hT' => syt_ext T' T (fun i => ?_) (fun i => ?_)⟩
    · rw [(hT' i).1, (hc i).1]
    · rw [(hT' i).2, (hc i).2]
  · intro T
    obtain ⟨m0, hm0, hU0⟩ := exist _ univ _ rfl (syt_ballot T)
    have hinv : ∀ x, m0 (m0 x) = x := fun x => (hm0.1 x (mem_univ x)).2.2
    let m : Equiv.Perm (Fin (2 * b)) := ⟨m0, m0, hinv, hinv⟩
    have hU : ∀ i, (∃ j, T.entry (0, j) = i) ↔ i < m i := by
      intro i
      have := hU0 i (mem_univ i)
      simp only [mem_filter, mem_univ, true_and] at this
      exact this
    have hpm : IsPerfectMatching m := fun i => ⟨(hm0.1 i (mem_univ i)).2.1, hinv i⟩
    refine ⟨m, ⟨hpm, fun a c h1 h2 => hm0.2 a (mem_univ _) c (mem_univ _) h1 h2, fun i => ⟨hU i, ?_⟩⟩, ?_⟩
    · rw [rows T i, hU i, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h (hpm i).1, fun h => h.le⟩
    · rintro m' ⟨hpm', hnc', hc'⟩
      have hN' : NCMOn univ (m' : Fin (2 * b) → Fin (2 * b)) :=
        ⟨fun x _ => ⟨mem_univ _, (hpm' x).1, (hpm' x).2⟩, fun a _ c _ h1 h2 => hnc' a c h1 h2⟩
      have hO' : OpensOn univ (m' : Fin (2 * b) → Fin (2 * b))
          (univ.filter (fun i : Fin (2 * b) => ∃ j, T.entry (0, j) = i)) := by
        intro x _
        simp only [mem_filter, mem_univ, true_and]
        exact (hc' x).1
      ext x
      exact congrArg Fin.val (uniq _ univ rfl _ m' m0 hN' hm0 hO' hU0 x (mem_univ x))
