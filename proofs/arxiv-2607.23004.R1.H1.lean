import OMAReductions.R_arxiv_2607_23004_R1
-- Step arxiv-2607.23004.R1.H1: hypothesis H1 of reduction arxiv-2607.23004.R1
-- Credit: Opus research team (Left to Solve), claude-opus-5-5. Szabó's family (European J. Combin. 20 (1999),
-- §5; arXiv:2607.23004 Thm 1.2): the star at m = ⌈N/2⌉ of sets of size at most 3, minus 2k blocked triples,
-- plus the 5-term progressions through m with steps d ≤ k = ⌊(N-1)/4⌋ and their two 4-term sub-progressions.
open OMA.S_arxiv_2607_23004
namespace OMA.AP2607

theorem isAP_single (a : ℕ) : IsAP {a} := by
  refine ⟨a, 1, 1, by norm_num, by norm_num, ?_⟩
  simp

theorem isAP_pair_lt (a b : ℕ) (h : a < b) : IsAP {a, b} := by
  refine ⟨a, b - a, 2, by norm_num, by omega, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp; omega⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; simp
    · right; simp; omega

theorem isAP_pair (a b : ℕ) : IsAP {a, b} := by
  rcases lt_trichotomy a b with h | h | h
  · exact isAP_pair_lt a b h
  · subst h; simpa using isAP_single a
  · rw [Finset.pair_comm]; exact isAP_pair_lt b a h

theorem isAP_of_card_le_two (s : Finset ℕ) (hne : s.Nonempty) (h : s.card ≤ 2) : IsAP s := by
  have h1 : 0 < s.card := Finset.card_pos.mpr hne
  by_cases h2 : s.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h2
    exact isAP_single a
  · have h3 : s.card = 2 := by omega
    obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h3
    exact isAP_pair a b

theorem isAP_Icc (a b : ℕ) (h : a ≤ b) : IsAP (Finset.Icc a b) := by
  refine ⟨a, 1, b + 1 - a, by omega, by norm_num, ?_⟩
  ext x
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hx; exact ⟨x - a, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩; omega

theorem family_mono {N : ℕ} {A B : Finset (Finset ℕ)} (h : IsArithInterFamily N A) (hB : B ⊆ A) :
    IsArithInterFamily N B :=
  ⟨hB.trans h.1, fun S hS T hT hne => h.2 S (hB hS) T (hB hT) hne⟩

theorem exists_of_ge {N m : ℕ} (A : Finset (Finset ℕ)) (h : IsArithInterFamily N A)
    (hc : m ≤ A.card) : ∃ B : Finset (Finset ℕ), IsArithInterFamily N B ∧ B.card = m := by
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B, family_mono h hB, hcard⟩

theorem star_family_c (N c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) :
    ∃ F : Finset (Finset ℕ), F.card = N.choose 2 + 1 ∧
      ∀ s ∈ F, c ∈ s ∧ s ⊆ Finset.Icc 1 N ∧ s.card ≤ 3 := by
  classical
  let U := Finset.Icc 1 N
  let P := U.powersetCard 2
  let F := insert {c} (P.image (insert c))
  have hcU : c ∈ U := Finset.mem_Icc.mpr ⟨hc1, hcN⟩
  have pp {p : Finset ℕ} (hp : p ∈ P) : p ⊆ U ∧ p.card = 2 := Finset.mem_powersetCard.mp hp
  have erase {p q : Finset ℕ} (hp : p ∈ P) (hq : q ∈ P) (eq : insert c p = insert c q) :
      p = q := by
    by_cases a : c ∈ p <;> by_cases b : c ∈ q
    · simpa [a, b] using eq
    · have := congrArg Finset.card eq; simp [a, b, (pp hp).2, (pp hq).2] at this
    · have := congrArg Finset.card eq; simp [a, b, (pp hp).2, (pp hq).2] at this
    · simpa [a, b] using congrArg (fun z : Finset ℕ => z.erase c) eq
  have fresh : ({c} : Finset ℕ) ∉ P.image (insert c) := by
    rintro h
    obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp h
    have card := Finset.card_le_card (Finset.subset_insert c p)
    rw [eq, (pp hp).2] at card; simp at card
  have size : F.card = N.choose 2 + 1 := by
    rw [Finset.card_insert_of_notMem fresh,
      Finset.card_image_of_injOn (fun _ hp _ hq => erase hp hq), Finset.card_powersetCard]
    simp [U]
  refine ⟨F, size, ?_⟩
  intro s hs
  rcases Finset.mem_insert.mp hs with rfl | mem
  · exact ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr hcU, by simp⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp mem
    refine ⟨Finset.mem_insert_self _ _, Finset.insert_subset hcU (pp hp).1, ?_⟩
    have := Finset.card_insert_le c p
    have sizep := (pp hp).2
    omega

theorem isAP3 (a b c : ℕ) (h1 : a < b) (h2 : b < c) (h3 : b - a = c - b) :
    IsAP {a, b, c} := by
  refine ⟨a, b - a, 3, by norm_num, by omega, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by omega⟩
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨2, by norm_num, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; omega
    · right; left; omega
    · right; right; omega

theorem isAP4 (a b c e : ℕ) (h1 : a < b) (h2 : b < c) (h3 : c < e) (h4 : b - a = c - b)
    (h5 : c - b = e - c) : IsAP {a, b, c, e} := by
  refine ⟨a, b - a, 4, by norm_num, by omega, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by omega⟩
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨2, by norm_num, by omega⟩
    · exact ⟨3, by norm_num, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega

theorem isAP5 (a b c e f : ℕ) (h1 : a < b) (h2 : b < c) (h3 : c < e) (h3' : e < f)
    (h4 : b - a = c - b) (h5 : c - b = e - c) (h6 : e - c = f - e) : IsAP {a, b, c, e, f} := by
  refine ⟨a, b - a, 5, by norm_num, by omega, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by omega⟩
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨2, by norm_num, by omega⟩
    · exact ⟨3, by norm_num, by omega⟩
    · exact ⟨4, by norm_num, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; omega

theorem card3_sorted (s : Finset ℕ) (h : s.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ s = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h
  obtain h | h | h | h | h | h : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
  · exact ⟨x, y, z, h.1, h.2, rfl⟩
  · exact ⟨x, z, y, h.1, h.2, by ext; simp; tauto⟩
  · exact ⟨y, x, z, h.1, h.2, by ext; simp; tauto⟩
  · exact ⟨y, z, x, h.1, h.2, by ext; simp; tauto⟩
  · exact ⟨z, x, y, h.1, h.2, by ext; simp; tauto⟩
  · exact ⟨z, y, x, h.1, h.2, by ext; simp; tauto⟩

theorem sub3 (m e : ℕ) (he : 0 < e) (hme : e ≤ m) (Y : Finset ℕ)
    (hY : ∀ x ∈ Y, x = m - e ∨ x = m ∨ x = m + e) (hm : m ∈ Y) : IsAP Y := by
  by_cases h1 : m - e ∈ Y <;> by_cases h2 : m + e ∈ Y
  · have : Y = {m - e, m, m + e} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hY x
      · rintro (h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP3 _ _ _ (by omega) (by omega) (by omega)
  · have : Y = {m - e, m} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m + e := fun h => h2 (h ▸ hx)
        omega
      · rintro (h | h) <;> subst h <;> assumption
    rw [this]; exact isAP_pair _ _
  · have : Y = {m, m + e} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m - e := fun h => h1 (h ▸ hx)
        omega
      · rintro (h | h) <;> subst h <;> assumption
    rw [this]; exact isAP_pair _ _
  · have : Y = {m} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m - e := fun h => h1 (h ▸ hx)
        have : x ≠ m + e := fun h => h2 (h ▸ hx)
        omega
      · rintro rfl; exact hm
    rw [this]; exact isAP_single _

theorem sub5 (m d : ℕ) (hd : 0 < d) (hdm : 2 * d ≤ m) (Y : Finset ℕ)
    (hY : ∀ x ∈ Y, x = m - 2 * d ∨ x = m - d ∨ x = m ∨ x = m + d ∨ x = m + 2 * d)
    (h1 : m - d ∈ Y) (h2 : m ∈ Y) (h3 : m + d ∈ Y) : IsAP Y := by
  by_cases a : m - 2 * d ∈ Y <;> by_cases b : m + 2 * d ∈ Y
  · have : Y = {m - 2 * d, m - d, m, m + d, m + 2 * d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hY x
      · rintro (h | h | h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · have : Y = {m - 2 * d, m - d, m, m + d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m + 2 * d := fun h => b (h ▸ hx)
        omega
      · rintro (h | h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP4 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · have : Y = {m - d, m, m + d, m + 2 * d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m - 2 * d := fun h => a (h ▸ hx)
        omega
      · rintro (h | h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP4 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · have : Y = {m - d, m, m + d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := hY x hx
        have : x ≠ m - 2 * d := fun h => a (h ▸ hx)
        have : x ≠ m + 2 * d := fun h => b (h ▸ hx)
        omega
      · rintro (h | h | h) <;> subst h <;> assumption
    rw [this]; exact isAP3 _ _ _ (by omega) (by omega) (by omega)

def gset (N m d j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x =>
    x = m - d ∨ x = m ∨ x = m + d ∨ (j ≠ 2 ∧ x = m - 2 * d) ∨ (j ≠ 1 ∧ x = m + 2 * d))

theorem mem_gset (N m d j x : ℕ) : x ∈ gset N m d j ↔ (1 ≤ x ∧ x ≤ N) ∧
    (x = m - d ∨ x = m ∨ x = m + d ∨ (j ≠ 2 ∧ x = m - 2 * d) ∨ (j ≠ 1 ∧ x = m + 2 * d)) := by
  simp only [gset, Finset.mem_filter, Finset.mem_Icc]

theorem gset_sub (N m d j : ℕ) : gset N m d j ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

theorem gset_card (N m k d j : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N)
    (hd1 : 1 ≤ d) (hdk : d ≤ k) : 4 ≤ (gset N m d j).card := by
  by_cases hj : j = 1
  · have hsub : ({m - 2 * d, m - d, m, m + d} : Finset ℕ) ⊆ gset N m d j := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_gset]
      omega
    have hc : ({m - 2 * d, m - d, m, m + d} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    exact hc ▸ Finset.card_le_card hsub
  · have hsub : ({m - d, m, m + d, m + 2 * d} : Finset ℕ) ⊆ gset N m d j := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_gset]
      omega
    have hc : ({m - d, m, m + d, m + 2 * d} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    exact hc ▸ Finset.card_le_card hsub

theorem gset_inj (N m k d j d' j' : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N)
    (hd1 : 1 ≤ d) (hdk : d ≤ k) (hd1' : 1 ≤ d') (hdk' : d' ≤ k) (hj : j < 3) (hj' : j' < 3)
    (h : gset N m d j = gset N m d' j') : d = d' ∧ j = j' := by
  have key : ∀ x, x ∈ gset N m d j ↔ x ∈ gset N m d' j' := fun x => by rw [h]
  have a1 : m + d ∈ gset N m d' j' := (key _).mp (by rw [mem_gset]; omega)
  have a2 : m + d' ∈ gset N m d j := (key _).mpr (by rw [mem_gset]; omega)
  rw [mem_gset] at a1 a2
  have hdd : d = d' := by omega
  subst hdd
  refine ⟨rfl, ?_⟩
  have b1 : j ≠ 2 → j' ≠ 2 := fun hh => by
    have : m - 2 * d ∈ gset N m d j' := (key _).mp (by rw [mem_gset]; omega)
    rw [mem_gset] at this; omega
  have b2 : j' ≠ 2 → j ≠ 2 := fun hh => by
    have : m - 2 * d ∈ gset N m d j := (key _).mpr (by rw [mem_gset]; omega)
    rw [mem_gset] at this; omega
  have b3 : j ≠ 1 → j' ≠ 1 := fun hh => by
    have : m + 2 * d ∈ gset N m d j' := (key _).mp (by rw [mem_gset]; omega)
    rw [mem_gset] at this; omega
  have b4 : j' ≠ 1 → j ≠ 1 := fun hh => by
    have : m + 2 * d ∈ gset N m d j := (key _).mpr (by rw [mem_gset]; omega)
    rw [mem_gset] at this; omega
  omega

theorem caseGG (m : ℕ) (s t : Finset ℕ) (hs : m ∈ s) (hsc : s.card ≤ 3) (ht : m ∈ t)
    (htc : t.card ≤ 3) (hne : s ≠ t) : IsAP (s ∩ t) := by
  apply isAP_of_card_le_two _ ⟨m, Finset.mem_inter.mpr ⟨hs, ht⟩⟩
  by_contra! big
  have a : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have b : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (a.symm.trans b)

def Blocked (m k : ℕ) (s : Finset ℕ) : Prop :=
  ∃ d ∈ Finset.Icc 1 k, s = {m - 2 * d, m, m + d} ∨ s = {m - d, m, m + 2 * d}

theorem caseGH (N m k d j : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N)
    (hd1 : 1 ≤ d) (hdk : d ≤ k) (hj : j < 3) (s : Finset ℕ) (hs : m ∈ s) (hsc : s.card ≤ 3)
    (hblock : ¬ Blocked m k s) :
    IsAP (s ∩ gset N m d j) := by
  have hmt : m ∈ gset N m d j := by rw [mem_gset]; omega
  by_cases hc : (s ∩ gset N m d j).card ≤ 2
  · exact isAP_of_card_le_two _ ⟨m, Finset.mem_inter.mpr ⟨hs, hmt⟩⟩ hc
  · have e : s ∩ gset N m d j = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hcs : s.card = 3 := by rw [e] at hc; omega
    have hst : s ⊆ gset N m d j := by rw [← e]; exact Finset.inter_subset_right
    rw [e]
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := card3_sorted s hcs
    have ha := hst (by simp : a ∈ ({a, b, c} : Finset ℕ))
    have hb := hst (by simp : b ∈ ({a, b, c} : Finset ℕ))
    have hc' := hst (by simp : c ∈ ({a, b, c} : Finset ℕ))
    simp only [mem_gset] at ha hb hc'
    have hmabc : m = a ∨ m = b ∨ m = c := by simpa using hs
    by_cases hap : b - a = c - b
    · exact isAP3 a b c hab hbc hap
    · exfalso
      have hdm : d ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hd1, hdk⟩
      have : (a = m - 2 * d ∧ b = m ∧ c = m + d) ∨ (a = m - d ∧ b = m ∧ c = m + 2 * d) := by
        omega
      rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact hblock ⟨d, hdm, Or.inl (by rw [h1, h2, h3])⟩
      · exact hblock ⟨d, hdm, Or.inr (by rw [h1, h2, h3])⟩

theorem caseHH (N m k d j d' j' : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N)
    (hd1 : 1 ≤ d) (hdk : d ≤ k) (hd1' : 1 ≤ d') (hdk' : d' ≤ k) :
    IsAP (gset N m d j ∩ gset N m d' j') := by
  have hmm : m ∈ gset N m d j ∩ gset N m d' j' := by
    rw [Finset.mem_inter, mem_gset, mem_gset]; omega
  by_cases hdd : d = d'
  · subst hdd
    apply sub5 m d (by omega) (by omega)
    · intro x hx
      rw [Finset.mem_inter, mem_gset, mem_gset] at hx
      omega
    · rw [Finset.mem_inter, mem_gset, mem_gset]; omega
    · exact hmm
    · rw [Finset.mem_inter, mem_gset, mem_gset]; omega
  · by_cases h1 : d' = 2 * d
    · apply sub3 m (2 * d) (by omega) (by omega)
      · intro x hx
        rw [Finset.mem_inter, mem_gset, mem_gset] at hx
        omega
      · exact hmm
    · by_cases h2 : d = 2 * d'
      · apply sub3 m (2 * d') (by omega) (by omega)
        · intro x hx
          rw [Finset.mem_inter, mem_gset, mem_gset] at hx
          omega
        · exact hmm
      · apply sub3 m d (by omega) (by omega)
        · intro x hx
          rw [Finset.mem_inter, mem_gset, mem_gset] at hx
          omega
        · exact hmm

theorem big_family (N m k : ℕ) (hm1 : 2 * k + 1 ≤ m) (hmN : m + 2 * k ≤ N) :
    ∃ F : Finset (Finset ℕ), IsArithInterFamily N F ∧ N.choose 2 + 1 + k ≤ F.card := by
  classical
  obtain ⟨S, hScard, hSprop⟩ := star_family_c N m (by omega) (by omega)
  let G := S.filter (fun s => ¬ Blocked m k s)
  let H := (Finset.Icc 1 k ×ˢ Finset.range 3).image (fun p => gset N m p.1 p.2)
  have hGS : ∀ s ∈ G, s ∈ S := fun s hs => (Finset.mem_filter.mp hs).1
  have hHmem : ∀ t ∈ H, ∃ d j, 1 ≤ d ∧ d ≤ k ∧ j < 3 ∧ t = gset N m d j := by
    intro t ht
    obtain ⟨⟨d, j⟩, hp, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    exact ⟨d, j, hp.1.1, hp.1.2, hp.2, rfl⟩
  have hHcard : H.card = 3 * k := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Nat.card_Icc, Finset.card_range]
    · simp; ring
    · rintro ⟨d, j⟩ hp ⟨d', j'⟩ hp' h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
        Finset.mem_range] at hp hp'
      have := gset_inj N m k d j d' j' hm1 hmN hp.1.1 hp.1.2 hp'.1.1 hp'.1.2 hp.2 hp'.2 h
      rw [this.1, this.2]
  have hdisj : Disjoint G H := by
    rw [Finset.disjoint_left]
    intro s hsG hsH
    obtain ⟨d, j, hd1, hdk, hj, rfl⟩ := hHmem s hsH
    have h1 := (hSprop _ (hGS _ hsG)).2.2
    have h2 := gset_card N m k d j hm1 hmN hd1 hdk
    omega
  have hGcard : S.card ≤ G.card + 2 * k := by
    have h1 : G.card + (S.filter (fun s => ¬ ¬ Blocked m k s)).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have hsub : S.filter (fun s => ¬ ¬ Blocked m k s) ⊆
        (Finset.Icc 1 k).image (fun d => ({m - 2 * d, m, m + d} : Finset ℕ)) ∪
        (Finset.Icc 1 k).image (fun d => ({m - d, m, m + 2 * d} : Finset ℕ)) := by
      intro s hs
      have hs' : Blocked m k s := not_not.mp (Finset.mem_filter.mp hs).2
      obtain ⟨d, hd, h | h⟩ := hs'
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, hd, h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd, h.symm⟩)
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le
      ((Finset.Icc 1 k).image (fun d => ({m - 2 * d, m, m + d} : Finset ℕ)))
      ((Finset.Icc 1 k).image (fun d => ({m - d, m, m + 2 * d} : Finset ℕ)))
    have h4 := Finset.card_image_le (s := Finset.Icc 1 k)
      (f := fun d => ({m - 2 * d, m, m + d} : Finset ℕ))
    have h5 := Finset.card_image_le (s := Finset.Icc 1 k)
      (f := fun d => ({m - d, m, m + 2 * d} : Finset ℕ))
    rw [Nat.card_Icc] at h4 h5
    omega
  refine ⟨G ∪ H, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rw [Finset.mem_powerset]
    rcases Finset.mem_union.mp hs with h | h
    · exact (hSprop s (hGS s h)).2.1
    · obtain ⟨d, j, -, -, -, rfl⟩ := hHmem s h
      exact gset_sub N m d j
  · intro s hs t ht hne
    rcases Finset.mem_union.mp hs with hsG | hsH <;> rcases Finset.mem_union.mp ht with htG | htH
    · have p1 := hSprop s (hGS s hsG)
      have p2 := hSprop t (hGS t htG)
      exact caseGG m s t p1.1 p1.2.2 p2.1 p2.2.2 hne
    · obtain ⟨d, j, hd1, hdk, hj, rfl⟩ := hHmem t htH
      have p1 := hSprop s (hGS s hsG)
      exact caseGH N m k d j hm1 hmN hd1 hdk hj s p1.1 p1.2.2 (Finset.mem_filter.mp hsG).2
    · obtain ⟨d, j, hd1, hdk, hj, rfl⟩ := hHmem s hsH
      have p2 := hSprop t (hGS t htG)
      rw [Finset.inter_comm]
      exact caseGH N m k d j hm1 hmN hd1 hdk hj t p2.1 p2.2.2 (Finset.mem_filter.mp htG).2
    · obtain ⟨d, j, hd1, hdk, hj, rfl⟩ := hHmem s hsH
      obtain ⟨d', j', hd1', hdk', hj', rfl⟩ := hHmem t htH
      exact caseHH N m k d j d' j' hm1 hmN hd1 hdk hd1' hdk'
  · rw [Finset.card_union_of_disjoint hdisj, hHcard]
    omega

theorem H1 : ∀ N : ℕ, 1 ≤ N → ∃ A : Finset (Finset ℕ), IsArithInterFamily N A ∧
    A.card = N.choose 2 + 1 + (N - 1) / 4 := by
  intro N hN
  obtain ⟨F, hF, hc⟩ := big_family N ((N + 1) / 2) ((N - 1) / 4) (by omega) (by omega)
  exact exists_of_ge F hF hc

end OMA.AP2607

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1.H1 := OMA.AP2607.H1
