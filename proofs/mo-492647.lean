import OMAStatements.S_mo_492647

namespace OMA.P_mo_492647

open OMA.S_mo_492647

variable {m : ℕ}

/-- Openers: points smaller than their partner. -/
def O (σ : Equiv.Perm (Fin m)) : Finset (Fin m) := Finset.univ.filter (fun u => u < σ u)

lemma mem_O {σ : Equiv.Perm (Fin m)} {u : Fin m} : u ∈ O σ ↔ u < σ u := by
  simp [O]

lemma card_O_two {σ : Equiv.Perm (Fin m)} (h : IsPerfectMatching σ) : 2 * (O σ).card = m := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun u => u < σ u)
  have h2 : ((Finset.univ : Finset (Fin m)).filter (fun u => ¬ u < σ u)).card = (O σ).card := by
    refine Finset.card_nbij' σ σ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [O, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have := (h a).2
      rw [(h a).1]
      exact lt_of_le_of_ne (not_lt.mp ha) this
    · intro a ha
      simp only [O, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [(h a).1]
      exact not_lt.mpr ha.le
    · intro a _
      exact (h a).1
    · intro a _
      exact (h a).1
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have : (O σ).card = ((Finset.univ : Finset (Fin m)).filter (fun u => u < σ u)).card := rfl
  omega

lemma own_transversal (σ : Equiv.Perm (Fin m)) (h : IsPerfectMatching σ) (u : Fin m) :
    ¬ (u ∈ O σ ∧ σ u ∈ O σ) := by
  rintro ⟨h1, h2⟩
  rw [mem_O] at h1 h2
  rw [(h u).1] at h2
  exact lt_asymm h1 h2

/-- Prefix count of openers. -/
def c (σ : Equiv.Perm (Fin m)) (k : ℕ) : ℕ := ((O σ).filter (fun u => u.val < k)).card

lemma prefix_le (τ : Equiv.Perm (Fin m)) (hτ : IsPerfectMatching τ) (S : Finset (Fin m))
    (hS : ∀ u, ¬ (u ∈ S ∧ τ u ∈ S)) (k : ℕ) :
    (S.filter (fun u => u.val < k)).card ≤ c τ k := by
  classical
  unfold c
  refine Finset.card_le_card_of_injOn (fun u => if u < τ u then u else τ u) ?_ ?_
  · intro u hu
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_O]
    split_ifs with h1
    · exact ⟨h1, hu.2⟩
    · have hne := (hτ u).2
      have hlt : τ u < u := lt_of_le_of_ne (not_lt.mp h1) hne
      refine ⟨?_, ?_⟩
      · rw [(hτ u).1]; exact hlt
      · have : (τ u).val < u.val := hlt
        omega
  · intro u hu v hv huv
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
    simp only at huv
    split_ifs at huv with h1 h2 h2
    · exact huv
    · exfalso
      apply hS u
      refine ⟨hu.1, ?_⟩
      rw [huv, (hτ v).1]; exact hv.1
    · exfalso
      apply hS v
      refine ⟨hv.1, ?_⟩
      rw [← huv, (hτ u).1]; exact hu.1
    · exact τ.injective huv

lemma filter_succ (A : Finset (Fin m)) (u : Fin m) :
    (A.filter (fun x => x.val < u.val + 1)).card =
      (A.filter (fun x => x.val < u.val)).card + if u ∈ A then 1 else 0 := by
  classical
  split_ifs with hu
  · have : A.filter (fun x => x.val < u.val + 1) = insert u (A.filter (fun x => x.val < u.val)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩
        by_cases hxu : x = u
        · left; exact hxu
        · right
          refine ⟨hx, ?_⟩
          have : x.val ≠ u.val := fun h => hxu (Fin.ext h)
          omega
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact ⟨hu, by omega⟩
        · exact ⟨hx, by omega⟩
    rw [this, Finset.card_insert_of_notMem]
    simp
  · congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, ?_⟩
      have : x ≠ u := fun h => hu (h ▸ hx)
      have : x.val ≠ u.val := fun h => this (Fin.ext h)
      omega
    · rintro ⟨hx, hlt⟩
      exact ⟨hx, by omega⟩

/-- The potential. -/
def Φ (σ : Equiv.Perm (Fin m)) : ℕ := ∑ k ∈ Finset.range (m + 1), c σ k

lemma O_eq_of_c_eq (σ τ : Equiv.Perm (Fin m)) (h : ∀ k ∈ Finset.range (m + 1), c σ k = c τ k) :
    O σ = O τ := by
  classical
  ext u
  have h1 := h u.val (by simp only [Finset.mem_range]; omega)
  have h2 := h (u.val + 1) (by simp only [Finset.mem_range]; omega)
  unfold c at h1 h2
  rw [filter_succ, filter_succ, h1] at h2
  constructor
  · intro hu
    by_contra hu'
    simp [hu, hu'] at h2
  · intro hu
    by_contra hu'
    simp [hu, hu'] at h2

/-- Noncrossing matchings with the same openers coincide: the key step. -/
lemma key (σ τ : Equiv.Perm (Fin m)) (hσ : IsPerfectMatching σ) (hτ : IsPerfectMatching τ)
    (hσn : IsNoncrossing σ) (hτn : IsNoncrossing τ) (hO : ∀ x, x < σ x ↔ x < τ x)
    (a : Fin m) (ha : a < σ a) (hlt : σ a < τ a)
    (hmin : ∀ x, a < x → x < σ a → x < σ x → σ x < σ a → σ x = τ x) : False := by
  set b := σ a with hb
  have hσb : σ b = a := (hσ a).1
  have step1 : ∀ x, a < x → x < b → a < σ x ∧ σ x < b := by
    intro x hax hxb
    rcases lt_trichotomy (σ x) a with h1 | h1 | h1
    · exfalso
      refine hσn (σ x) a h1 ?_ ?_
      · rw [(hσ x).1]; exact hax
      · rw [(hσ x).1]; exact hxb
    · exfalso
      have : x = b := by rw [hb, ← h1, (hσ x).1]
      exact absurd this (ne_of_lt hxb)
    · refine ⟨h1, ?_⟩
      rcases lt_trichotomy (σ x) b with h2 | h2 | h2
      · exact h2
      · exfalso
        have : x = a := by rw [← (hσ x).1, h2, hσb]
        exact absurd this (ne_of_gt hax)
      · exfalso
        exact hσn a x hax hxb h2
  have step2 : ∀ x, a < x → x < b → τ x = σ x := by
    intro x hax hxb
    rcases lt_or_gt_of_ne (hσ x).2 with h1 | h1
    · -- σ x < x
      set y := σ x with hy
      have hy1 := step1 x hax hxb
      have hyx : σ y = x := (hσ x).1
      have hyo : y < σ y := by rw [hyx]; exact h1
      have := hmin y hy1.1 hy1.2 hyo (by rw [hyx]; exact hxb)
      rw [hyx] at this
      rw [this, (hτ y).1]
    · have hx1 := step1 x hax hxb
      exact (hmin x hax hxb h1 hx1.2).symm
  -- now consider τ b
  have hbo : ¬ b < τ b := by
    rw [← hO]; rw [hσb]; exact not_lt.mpr ha.le
  have hτb : τ b < b := lt_of_le_of_ne (not_lt.mp hbo) (hτ b).2
  have hτb_ne : τ b ≠ a := by
    intro h
    have : τ a = b := by rw [← h, (hτ b).1]
    exact absurd this (ne_of_gt hlt)
  rcases lt_or_gt_of_ne hτb_ne with h1 | h1
  · exact hτn (τ b) a h1 (by rw [(hτ b).1]; exact ha) (by rw [(hτ b).1]; exact hlt)
  · have e := step2 (τ b) h1 hτb
    rw [(hτ b).1] at e
    have := (step1 (τ b) h1 hτb).2
    rw [← e] at this
    exact lt_irrefl _ this

lemma eq_of_O_eq (σ τ : Equiv.Perm (Fin m)) (hσ : IsPerfectMatching σ) (hτ : IsPerfectMatching τ)
    (hσn : IsNoncrossing σ) (hτn : IsNoncrossing τ) (hO : O σ = O τ) : σ = τ := by
  classical
  have hO' : ∀ x, x < σ x ↔ x < τ x := by
    intro x; rw [← mem_O, ← mem_O, hO]
  by_contra hne
  have hD : (Finset.univ.filter (fun a => a < σ a ∧ σ a ≠ τ a)).Nonempty := by
    obtain ⟨x, hx⟩ : ∃ x, σ x ≠ τ x := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    rcases lt_or_gt_of_ne (hσ x).2 with h1 | h1
    · refine ⟨σ x, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [(hσ x).1]; exact h1, ?_⟩
      rw [(hσ x).1]
      intro h
      have h' : τ x = σ x := by
        conv_lhs => rw [h]
        exact (hτ (σ x)).1
      exact hx h'.symm
    · exact ⟨x, by simp [h1, hx]⟩
  obtain ⟨a, haD, hamin⟩ := Finset.exists_min_image _
    (fun a => min (σ a).val (τ a).val - a.val) hD
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haD hamin
  obtain ⟨ha, hne'⟩ := haD
  have hta : a < τ a := (hO' a).mp ha
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · refine key σ τ hσ hτ hσn hτn hO' a ha hlt ?_
    intro x hax hxb hxo hσx
    by_contra hx
    have := hamin x ⟨hxo, hx⟩
    have h1 : min (σ a).val (τ a).val = (σ a).val := min_eq_left (le_of_lt hlt)
    have h2 : min (σ x).val (τ x).val ≤ (σ x).val := min_le_left _ _
    have : (σ x).val < (σ a).val := hσx
    have : a.val < x.val := hax
    omega
  · refine key τ σ hτ hσ hτn hσn (fun x => (hO' x).symm) a hta hlt ?_
    intro x hax hxb hxo hσx
    by_contra hx
    have := hamin x ⟨(hO' x).mpr hxo, Ne.symm hx⟩
    have h1 : min (σ a).val (τ a).val = (τ a).val := min_eq_right (le_of_lt hlt)
    have h2 : min (σ x).val (τ x).val ≤ (τ x).val := min_le_right _ _
    have : (τ x).val < (τ a).val := hσx
    have : a.val < x.val := hax
    omega

lemma separates (σ τ : Equiv.Perm (Fin m)) (hσ : IsPerfectMatching σ) (hτ : IsPerfectMatching τ)
    (hσn : IsNoncrossing σ) (hτn : IsNoncrossing τ) (hne : σ ≠ τ) (hΦ : Φ τ ≤ Φ σ) :
    ∃ u ∈ O σ, τ u ∈ O σ := by
  by_contra hcon
  push Not at hcon
  have hS : ∀ u, ¬ (u ∈ O σ ∧ τ u ∈ O σ) := fun u ⟨h1, h2⟩ => hcon u h1 h2
  have hle : ∀ k ∈ Finset.range (m + 1), c σ k ≤ c τ k := fun k _ => prefix_le τ hτ (O σ) hS k
  have heq : Φ σ = Φ τ := le_antisymm (Finset.sum_le_sum hle) hΦ
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp heq
  exact hne (eq_of_O_eq σ τ hσ hτ hσn hτn (O_eq_of_c_eq σ τ hall))

lemma build :
    ∀ T : Finset (Equiv.Perm (Fin m)), ∃ L : List (Equiv.Perm (Fin m) × Finset (Fin m)),
      (∀ σ, σ ∈ L.map Prod.fst ↔ σ ∈ T) ∧ (∀ p ∈ L, p.2 = O p.1) ∧
      L.Pairwise (fun p q => Φ q.1 ≤ Φ p.1 ∧ p.1 ≠ q.1) := by
  classical
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨[], by simp [hT], by simp, List.Pairwise.nil⟩
    · obtain ⟨σ, hσT, hσmax⟩ := Finset.exists_max_image T Φ hT
      obtain ⟨L, hL1, hL2, hL3⟩ := ih (T.erase σ) (Finset.erase_ssubset hσT)
      refine ⟨(σ, O σ) :: L, ?_, ?_, ?_⟩
      · intro τ
        simp only [List.map_cons, List.mem_cons, hL1, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, h⟩)
          · exact hσT
          · exact h
        · intro h
          by_cases hτ : τ = σ
          · left; exact hτ
          · right; exact ⟨hτ, h⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · rfl
        · exact hL2 p hp
      · refine List.Pairwise.cons ?_ hL3
        intro q hq
        have hq' : q.1 ∈ T.erase σ := (hL1 q.1).mp (List.mem_map_of_mem hq)
        rw [Finset.mem_erase] at hq'
        exact ⟨hσmax q.1 hq'.2, Ne.symm hq'.1⟩

theorem solution_main : ∀ n : ℕ, ∃ L : List (Equiv.Perm (Fin (2 * n)) × Finset (Fin (2 * n))),
    (L.map Prod.fst).Nodup ∧
    (∀ σ : Equiv.Perm (Fin (2 * n)),
      σ ∈ L.map Prod.fst ↔ IsPerfectMatching σ ∧ IsNoncrossing σ) ∧
    (∀ p ∈ L, p.2.card = n ∧ ∀ u, ¬ (u ∈ p.2 ∧ p.1 u ∈ p.2)) ∧
    L.Pairwise (fun p q => ∃ u ∈ p.2, q.1 u ∈ p.2) := by
  classical
  intro n
  obtain ⟨L, hL1, hL2, hL3⟩ := build (m := 2 * n)
    (Finset.univ.filter (fun σ => IsPerfectMatching σ ∧ IsNoncrossing σ))
  have hmem : ∀ p ∈ L, IsPerfectMatching p.1 ∧ IsNoncrossing p.1 := by
    intro p hp
    have := (hL1 p.1).mp (List.mem_map_of_mem hp)
    simpa using this
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact hL3.imp (fun h => h.2)
  · intro σ
    rw [hL1]
    simp
  · intro p hp
    rw [hL2 p hp]
    have h := (hmem p hp).1
    refine ⟨?_, own_transversal p.1 h⟩
    have := card_O_two h
    omega
  · refine hL3.imp_of_mem ?_
    intro p q hp hq hpq
    rw [hL2 p hp]
    exact separates p.1 q.1 (hmem p hp).1 (hmem q hq).1 (hmem p hp).2 (hmem q hq).2 hpq.2 hpq.1

end OMA.P_mo_492647

theorem OMA.solution : type_of% @OMA.S_mo_492647.main := OMA.P_mo_492647.solution_main
