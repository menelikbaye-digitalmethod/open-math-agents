import OMAStatements.S_arxiv_2304_14167

-- Reduction arxiv-2304.14167.R2 of the sum-intersecting family conjecture.
-- Credit: @xyzzyy

namespace OMA.R_arxiv_2304_14167_R2

open Finset OMA.S_arxiv_2304_14167

private theorem sum_distinct {G A B : Finset ℕ}
    (hpos : ∀ u ∈ G, 0 < u) (hA : A ⊆ G)
    (h : ∃ x ∈ A ∩ B, ∃ y ∈ A ∩ B, ∃ z ∈ A ∩ B, x + y = z) :
    ∃ x ∈ A ∩ B, ∃ z ∈ A ∩ B, x ≠ z := by
  obtain ⟨x, hx, y, hy, z, hz, he⟩ := h
  exact ⟨x, hx, z, hz, by have := hpos y (hA (mem_inter.mp hy).1); omega⟩

private theorem common_element_bound (n : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ A ∈ F, A ⊆ Icc 1 n) (hI : SumIntersecting F)
    (x : ℕ) (hx : x ∈ Icc 1 n) (hcommon : ∀ A ∈ F, x ∈ A) :
    4 * F.card ≤ 2 ^ n := by
  let G := Icc 1 n
  let erased := F.image (fun A => A.erase x)
  let complements := F.image (fun A => G \ A)
  have he : erased.card = F.card := by
    apply card_image_of_injOn
    intro A hA B hB hab
    simpa [insert_erase (hcommon A hA), insert_erase (hcommon B hB)]
      using congrArg (insert x) hab
  have hc : complements.card = F.card := by
    apply card_image_of_injOn
    intro A hA B hB hab
    change Icc 1 n \ A = Icc 1 n \ B at hab
    ext v
    constructor
    · intro hv
      by_contra hnot
      have h := mem_sdiff.mpr ⟨hF A hA hv, hnot⟩
      rw [← hab] at h
      exact (mem_sdiff.mp h).2 hv
    · intro hv
      by_contra hnot
      have h := mem_sdiff.mpr ⟨hF B hB hv, hnot⟩
      rw [hab] at h
      exact (mem_sdiff.mp h).2 hv
  have hdis : Disjoint erased complements := by
    refine disjoint_left.mpr ?_
    intro C hC hC'
    obtain ⟨A, hA, heq⟩ := mem_image.mp hC
    obtain ⟨B, hB, heq'⟩ := mem_image.mp hC'
    have only_x (v : ℕ) (hv : v ∈ A ∩ B) : v = x := by
      by_contra hn
      have hv' : v ∈ A.erase x := mem_erase.mpr ⟨hn, (mem_inter.mp hv).1⟩
      rw [heq, ← heq'] at hv'
      exact (mem_sdiff.mp hv').2 (mem_inter.mp hv).2
    obtain ⟨u, hu, v, hv, hne⟩ := sum_distinct
      (fun i hi => (mem_Icc.mp hi).1) (hF A hA) (hI A hA B hB)
    exact hne ((only_x u hu).trans (only_x v hv).symm)
  have hsub : erased ∪ complements ⊆ (G.erase x).powerset := by
    intro C hC
    apply mem_powerset.mpr
    rcases mem_union.mp hC with hC | hC
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
      intro v hv
      obtain ⟨hn, hv⟩ := mem_erase.mp hv
      exact mem_erase.mpr ⟨hn, hF A hA hv⟩
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
      intro v hv
      obtain ⟨hg, hn⟩ := mem_sdiff.mp hv
      exact mem_erase.mpr ⟨fun eq => hn (eq ▸ hcommon A hA), hg⟩
  have hcard := card_le_card hsub
  have hn : 1 ≤ n := (mem_Icc.mp hx).1.trans (mem_Icc.mp hx).2
  have hG : G.card = n := by simp [G, Nat.card_Icc]
  rw [card_union_of_disjoint hdis, he, hc, card_powerset, card_erase_of_mem hx, hG] at hcard
  have hp : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
  omega

private theorem doubles_of_pair {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : ∃ x ∈ ({p, q} : Finset ℕ), ∃ y ∈ ({p, q} : Finset ℕ),
      ∃ z ∈ ({p, q} : Finset ℕ), x + y = z) :
    p + p = q ∨ q + q = p := by
  obtain ⟨x, hx, y, hy, z, hz, he⟩ := h
  simp only [mem_insert, mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with h | h <;> omega

private theorem card_at_least_four (n : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ A ∈ F, A ⊆ Icc 1 n) (hI : SumIntersecting F)
    (hempty : ∀ x ∈ Icc 1 n, ∃ A ∈ F, x ∉ A) (A : Finset ℕ) (hA : A ∈ F) :
    4 ≤ A.card := by
  have hpos (i : ℕ) (hi : i ∈ A) : 0 < i := (mem_Icc.mp (hF A hA hi)).1
  obtain ⟨x, hx, z, hz, hn⟩ := sum_distinct
    (fun i hi => (mem_Icc.mp hi).1) (hF A hA) (hI A hA A hA)
  have hs : ({x, z} : Finset ℕ) ⊆ A := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨(mem_inter.mp hx).1, (mem_inter.mp hz).1⟩
  have hp : ({x, z} : Finset ℕ).card = 2 := by simp [hn]
  have hc := card_le_card hs
  rw [hp] at hc
  by_contra! small
  have erase_sum (u : ℕ) (hu : u ∈ A) :
      ∃ x ∈ A.erase u, ∃ y ∈ A.erase u, ∃ z ∈ A.erase u, x + y = z := by
    obtain ⟨B, hB, hnot⟩ := hempty u (hF A hA hu)
    obtain ⟨x, hx, y, hy, z, hz, he⟩ := hI A hA B hB
    have sub : A ∩ B ⊆ A.erase u := by
      intro v hv
      obtain ⟨ha, hb⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨fun e => hnot (e ▸ hb), ha⟩
    exact ⟨x, sub hx, y, sub hy, z, sub hz, he⟩
  have hsmall : A.card = 2 ∨ A.card = 3 := by omega
  rcases hsmall with hTwo | hThree
  · have hpair : ({x, z} : Finset ℕ) = A :=
      eq_of_subset_of_card_le hs (hTwo.trans hp.symm).le
    have h := erase_sum x (mem_inter.mp hx).1
    rw [← hpair] at h
    obtain ⟨u, hu, v, hv, w, hw, he⟩ := h
    have hmem (i : ℕ) (hi : i ∈ ({x, z} : Finset ℕ).erase x) : i = z := by
      obtain ⟨hne, hm⟩ := mem_erase.mp hi
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
    have := hpos z (mem_inter.mp hz).1
    rw [hmem u hu, hmem v hv, hmem w hw] at he
    omega
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.mp hThree
    have ep : ({p, q, r} : Finset ℕ).erase p = {q, r} := by
      ext i
      simp only [mem_erase, mem_insert, mem_singleton]
      grind
    have eq : ({p, q, r} : Finset ℕ).erase q = {p, r} := by
      ext i
      simp only [mem_erase, mem_insert, mem_singleton]
      grind
    have er : ({p, q, r} : Finset ℕ).erase r = {p, q} := by
      ext i
      simp only [mem_erase, mem_insert, mem_singleton]
      grind
    have hp := hpos p (by simp)
    have hq := hpos q (by simp)
    have hr := hpos r (by simp)
    have hqr' := erase_sum p (by simp)
    have hpr' := erase_sum q (by simp)
    have hpq' := erase_sum r (by simp)
    rw [ep] at hqr'
    rw [eq] at hpr'
    rw [er] at hpq'
    rcases doubles_of_pair hq hr hqr' with h | h <;>
      rcases doubles_of_pair hp hr hpr' with h' | h' <;>
      rcases doubles_of_pair hp hq hpq' with h'' | h'' <;> omega

/-- Families with empty total intersection and a member of size four. -/
def H1 : Prop :=
  ∀ n (F : Finset (Finset ℕ)), (∀ A ∈ F, A ⊆ Icc 1 n) → SumIntersecting F →
    (∀ x ∈ Icc 1 n, ∃ A ∈ F, x ∉ A) → (∃ A ∈ F, A.card = 4) →
    4 * F.card ≤ 2 ^ n

/-- Families with empty total intersection whose members all have size at least five. -/
def H2 : Prop :=
  ∀ n (F : Finset (Finset ℕ)), (∀ A ∈ F, A ⊆ Icc 1 n) → SumIntersecting F →
    (∀ x ∈ Icc 1 n, ∃ A ∈ F, x ∉ A) → (∀ A ∈ F, 5 ≤ A.card) →
    4 * F.card ≤ 2 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2304_14167.main := by
  intro four large n F hF hI
  by_cases h : ∃ x ∈ Icc 1 n, ∀ A ∈ F, x ∈ A
  · obtain ⟨x, hx, hxF⟩ := h
    exact common_element_bound n F hF hI x hx hxF
  · push Not at h
    by_cases hfour : ∃ A ∈ F, A.card = 4
    · exact four n F hF hI h hfour
    · push Not at hfour
      exact large n F hF hI h (fun A hA => by
        have := card_at_least_four n F hF hI h A hA
        have := hfour A hA
        omega)

end OMA.R_arxiv_2304_14167_R2
