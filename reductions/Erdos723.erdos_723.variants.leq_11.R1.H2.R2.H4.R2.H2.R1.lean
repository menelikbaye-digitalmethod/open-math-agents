import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H2
-- Credit: @denstu473

/-!
Normalize the weight-19 support and its six 5-secants by relabeling points and lines.
The remaining cases distinguish the maximum concurrency of the 5-secants.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1

open Finset

private abbrev Incidence := Fin 111 → Fin 111 → Bool

private def Plane (M : Incidence) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)

private def secant (M : Incidence) (S : Finset (Fin 111)) (l : Fin 111) : ℕ :=
  (S.filter fun p => M l p = true).card

private def degree (M : Incidence) (S : Finset (Fin 111)) (p : Fin 111) (j : ℕ) : ℕ :=
  (univ.filter fun l => secant M S l = j ∧ M l p = true).card

private def Orthogonal (M : Incidence) (S : Finset (Fin 111)) : Prop :=
  ∀ z : Fin 111 → ZMod 2,
    (∀ l, (∑ p, (if M l p = true then (1 : ZMod 2) else 0) * z p) = 0) →
    (∑ p ∈ S, z p) = 0

private abbrev support : Finset (Fin 111) := Iio 19
private abbrev heavyRows : Finset (Fin 111) := Iio 6

private def Normalized (M : Incidence) : Prop :=
  Plane M ∧
  (∀ l, secant M support l = 5 ↔ l ∈ heavyRows) ∧
  (∀ l, secant M support l = 1 ∨ secant M support l = 3 ∨ secant M support l = 5) ∧
  (univ.filter fun l => secant M support l = 1).card = 68 ∧
  (univ.filter fun l => secant M support l = 3).card = 37 ∧
  (∀ p, degree M support p 3 + 2 * degree M support p 5 = if p ∈ support then 9 else 4) ∧
  Orthogonal M support

private lemma map_membership {s t : Finset (Fin 111)} {e : Equiv.Perm (Fin 111)}
    (h : s.map e.toEmbedding = t) (x : Fin 111) : x ∈ s ↔ e x ∈ t := by
  rw [← h]
  simp

private lemma relabel_plane (M : Incidence) (e f : Equiv.Perm (Fin 111))
    (h : Plane M) : Plane (fun l p => M (e l) (f p)) := by
  obtain ⟨hL, hP, hLL, hPP⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    rw [← hL (e l)]
    exact card_equiv f (by simp)
  · intro p
    rw [← hP (f p)]
    exact card_equiv e (by simp)
  · intro l m hne
    obtain ⟨p, hp, hu⟩ := hLL (e l) (e m) (fun he => hne (e.injective he))
    exact ⟨f.symm p, by simpa, fun q hq => f.injective (by simpa using hu (f q) hq)⟩
  · intro p q hne
    obtain ⟨l, hl, hu⟩ := hPP (f p) (f q) (fun he => hne (f.injective he))
    exact ⟨e.symm l, by simpa, fun m hm => e.injective (by simpa using hu (e m) hm)⟩

private lemma relabel_orthogonal (M : Incidence) (S : Finset (Fin 111))
    (e f : Equiv.Perm (Fin 111)) (hf : support.map f.toEmbedding = S)
    (h : Orthogonal M S) : Orthogonal (fun l p => M (e l) (f p)) support := by
  intro z hz
  let z' : Fin 111 → ZMod 2 := fun p => z (f.symm p)
  have hz' : ∀ l, (∑ p, (if M l p = true then (1 : ZMod 2) else 0) * z' p) = 0 := by
    intro l
    rw [← Equiv.sum_comp f (fun p => (if M l p = true then (1 : ZMod 2) else 0) * z' p)]
    simpa [z'] using hz (e.symm l)
  have hs := h z' hz'
  rw [← hf, sum_map] at hs
  simpa [z'] using hs

private lemma normalize (M : Incidence) (S : Finset (Fin 111))
    (hplane : Plane M) (hS : S.card = 19)
    (hk : ∀ l, secant M S l = 1 ∨ secant M S l = 3 ∨ secant M S l = 5)
    (hn₁ : (univ.filter fun l => secant M S l = 1).card = 68)
    (hn₃ : (univ.filter fun l => secant M S l = 3).card = 37)
    (hn₅ : (univ.filter fun l => secant M S l = 5).card = 6)
    (hd : ∀ p, degree M S p 3 + 2 * degree M S p 5 = if p ∈ S then 9 else 4)
    (horth : Orthogonal M S) : ∃ N, Normalized N := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq heavyRows
    (univ.filter fun l => secant M S l = 5) (by simp [Fin.card_Iio, hn₅])
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_map_finset_eq support S (by simp [Fin.card_Iio, hS])
  let N : Incidence := fun l p => M (e l) (f p)
  have hk' (l : Fin 111) : secant N support l = secant M S (e l) :=
    card_equiv f (by intro p; simp [N, map_membership hf p])
  have hn' (j : ℕ) :
      (univ.filter fun l => secant N support l = j).card =
      (univ.filter fun l => secant M S l = j).card :=
    card_equiv e (by simp [hk'])
  have hd' (p : Fin 111) (j : ℕ) : degree N support p j = degree M S (f p) j :=
    card_equiv e (by simp [N, hk'])
  refine ⟨N, relabel_plane M e f hplane, ?_, ?_, (hn' 1).trans hn₁, (hn' 3).trans hn₃,
    ?_, relabel_orthogonal M S e f hf horth⟩
  · intro l
    simpa [hk'] using (map_membership he l).symm
  · intro l
    simpa only [hk'] using hk (e l)
  · intro p
    simpa only [hd', map_membership hf p] using hd (f p)

private def heavyAt (M : Incidence) (p : Fin 111) : Finset (Fin 111) :=
  heavyRows.filter fun l => M l p = true

private lemma heavyAt_card {M : Incidence} (h : Normalized M) (p : Fin 111) :
    (heavyAt M p).card = degree M support p 5 := by
  unfold heavyAt degree
  congr 1
  ext l
  simp [h.2.1]

private lemma heavy_bounds {M : Incidence} (h : Normalized M) (p : Fin 111) :
    (heavyAt M p).card ≤ 4 ∧ (p ∉ support → (heavyAt M p).card ≤ 2) := by
  have hd := h.2.2.2.2.2.1 p
  rw [← heavyAt_card h p] at hd
  by_cases hp : p ∈ support <;> simp [hp] at hd ⊢ <;> omega

private lemma four_unique {M : Incidence} (h : Normalized M) {p q : Fin 111}
    (hp : (heavyAt M p).card = 4) (hq : (heavyAt M q).card = 4) : p = q := by
  by_contra hne
  obtain ⟨l, _, hl⟩ := h.1.2.2.2 p q hne
  have hinter : (heavyAt M p ∩ heavyAt M q).card ≤ 1 := by
    rw [← card_singleton l]
    apply card_le_card
    intro m hm
    obtain ⟨hmp, hmq⟩ := mem_inter.mp hm
    exact mem_singleton.mpr (hl m ⟨(mem_filter.mp hmp).2, (mem_filter.mp hmq).2⟩)
  have hunion : (heavyAt M p ∪ heavyAt M q).card ≤ 6 := by
    have hc : heavyRows.card = 6 := by simp [Fin.card_Iio]
    rw [← hc]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hsum := card_union_add_card_inter (heavyAt M p) (heavyAt M q)
  omega

-- The six heavy lines have pairwise distinct intersections.
def H1 : Prop :=
  ∀ M, Normalized M →
    (∀ p, (heavyAt M p).card ≤ 2) → False

-- Triple intersections occur, and every such intersection is in the support.
def H2 : Prop :=
  ∀ M, Normalized M →
    (∀ p, (heavyAt M p).card ≤ 3) →
    (∀ p, p ∉ support → (heavyAt M p).card ≤ 2) →
    (∃ p ∈ support, (heavyAt M p).card = 3) → False

-- Four heavy lines form a pencil through a unique support point.
def H3 : Prop :=
  ∀ M, Normalized M →
    (∀ p, p ∉ support → (heavyAt M p).card ≤ 2) →
    (∃ p ∈ support, (heavyAt M p).card = 4 ∧
      ∀ q, q ≠ p → (heavyAt M q).card ≤ 3) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H2 := by
  intro h₁ h₂ h₃ M hL hP hLL hPP
  dsimp only
  rintro ⟨S, ⟨hS, hk, ⟨hn₁, hn₃, hn₅⟩, hd⟩, horth⟩
  obtain ⟨N, hN⟩ := normalize M S ⟨hL, hP, hLL, hPP⟩ hS hk hn₁ hn₃ hn₅ hd horth
  have hout (p : Fin 111) := (heavy_bounds hN p).2
  by_cases hfour : ∃ p, (heavyAt N p).card = 4
  · obtain ⟨p, hp⟩ := hfour
    have hpS : p ∈ support := by
      by_contra h
      have := hout p h
      omega
    refine h₃ N hN hout ⟨p, hpS, hp, ?_⟩
    intro q hqp
    have hle := (heavy_bounds hN q).1
    have hne : (heavyAt N q).card ≠ 4 := fun hq => hqp (four_unique hN hq hp)
    omega
  · have hle (p : Fin 111) : (heavyAt N p).card ≤ 3 := by
      have hbound := (heavy_bounds hN p).1
      have hne : (heavyAt N p).card ≠ 4 := fun hp => hfour ⟨p, hp⟩
      omega
    by_cases hthree : ∃ p, (heavyAt N p).card = 3
    · obtain ⟨p, hp⟩ := hthree
      have hpS : p ∈ support := by
        by_contra h
        have := hout p h
        omega
      exact h₂ N hN hle hout ⟨p, hpS, hp⟩
    · apply h₁ N hN
      intro p
      have hbound := hle p
      have hne : (heavyAt N p).card ≠ 3 := fun hp => hthree ⟨p, hp⟩
      omega

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H2_R1
