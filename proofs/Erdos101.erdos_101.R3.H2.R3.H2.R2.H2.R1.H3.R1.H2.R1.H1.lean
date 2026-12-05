import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R1_H2_R1
import Mathlib

open Finset Classical in
lemma forcedCount (P : Type) [DecidableEq P] (B X : Finset P) (hX : X ⊆ B) (g : P → Fin 12) :
    12 ^ (B.card - X.card) ≤
      (Finset.univ.filter (fun c : B → Fin 12 => ∀ a (ha : a ∈ X), c ⟨a, hX ha⟩ = g a)).card := by
  have hcard : (Finset.univ : Finset ((B \ X : Finset P) → Fin 12)).card = 12 ^ (B.card - X.card) := by
    simp [Finset.card_sdiff_of_subset hX]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn
    (fun d : (B \ X : Finset P) → Fin 12 =>
      (fun b : B => if hb : b.1 ∈ X then g b.1 else d ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩))
  · intro d _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    intro a ha
    simp [ha]
  · intro d _ d' _ h
    funext b
    have := congrFun h ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩
    simpa [(Finset.mem_sdiff.mp b.2).2] using this

open Finset Classical in
theorem colorLemma : ∀ (P A : Type) [DecidableEq P] [DecidableEq A] (B : Finset P) (F : Finset A)
    (U : A → Finset P) (W : P → Finset P),
    (∀ s ∈ F, (U s).card ≤ 12 ∧ (∀ p ∈ U s, W p ⊆ B ∧ (W p).card ≤ 4) ∧
      (∀ p ∈ U s, ∀ q ∈ U s, p ≠ q → Disjoint (W p) (W q))) →
    ∃ color : P → Fin 12, ∃ G : Finset A, G ⊆ F ∧ F.card ≤ 12 ^ 48 * G.card ∧
      ∀ s ∈ G, ∃ tag : P → Fin 12, Set.InjOn tag (U s : Set P) ∧
        ∀ p ∈ U s, ∀ a ∈ W p, color a = tag p := by
  intro P A _ _ B F U W h
  let col : (B → Fin 12) → P → Fin 12 := fun c a => if ha : a ∈ B then c ⟨a, ha⟩ else 0
  let Good : A → (B → Fin 12) → Prop := fun s c =>
    ∃ tag : P → Fin 12, Set.InjOn tag (U s : Set P) ∧ ∀ p ∈ U s, ∀ a ∈ W p, col c a = tag p
  -- main counting claim
  have claim : ∀ s ∈ F, 12 ^ B.card ≤ 12 ^ 48 * (Finset.univ.filter (fun c => Good s c)).card := by
    intro s hs
    obtain ⟨hU, hW, hdis⟩ := h s hs
    set X := (U s).biUnion W with hXdef
    have hXB : X ⊆ B := by
      intro a ha
      obtain ⟨p, hp, hap⟩ := Finset.mem_biUnion.mp ha
      exact (hW p hp).1 hap
    have hX48 : X.card ≤ 48 := by
      calc X.card ≤ ∑ p ∈ U s, (W p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ U s, 4 := Finset.sum_le_sum (fun p hp => (hW p hp).2)
        _ = 4 * (U s).card := by simp [mul_comm]
        _ ≤ 48 := by omega
    -- injective tag
    obtain ⟨f⟩ : Nonempty ((U s) ↪ Fin 12) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hU)
    let tag : P → Fin 12 := fun p => if hp : p ∈ U s then f ⟨p, hp⟩ else 0
    have htag_inj : Set.InjOn tag (U s : Set P) := by
      intro p hp q hq hpq
      simp only [Finset.mem_coe] at hp hq
      simp only [tag, hp, hq, dite_true] at hpq
      exact congrArg Subtype.val (f.injective hpq)
    let g : P → Fin 12 := fun a => if h' : ∃ p ∈ U s, a ∈ W p then tag h'.choose else 0
    have hg : ∀ p ∈ U s, ∀ a ∈ W p, g a = tag p := by
      intro p hp a ha
      have h' : ∃ p ∈ U s, a ∈ W p := ⟨p, hp, ha⟩
      simp only [g, h', dite_true]
      obtain ⟨hq, haq⟩ := h'.choose_spec
      by_cases hpq : h'.choose = p
      · rw [hpq]
      · exfalso
        exact Finset.disjoint_left.mp (hdis _ hq p hp hpq) haq ha
    have hsub := forcedCount P B X hXB g
    have hle : (Finset.univ.filter (fun c : B → Fin 12 => ∀ a (ha : a ∈ X), c ⟨a, hXB ha⟩ = g a)) ⊆
        Finset.univ.filter (fun c => Good s c) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨tag, htag_inj, ?_⟩
      intro p hp a ha
      have haX : a ∈ X := Finset.mem_biUnion.mpr ⟨p, hp, ha⟩
      have haB := hXB haX
      simp only [col, haB, dite_true]
      rw [hc a haX, hg p hp a ha]
    have hcardle := Finset.card_le_card hle
    have hBX : B.card = (B.card - X.card) + X.card := by
      have := Finset.card_le_card hXB; omega
    calc 12 ^ B.card = 12 ^ (B.card - X.card) * 12 ^ X.card := by rw [← pow_add, ← hBX]
      _ ≤ (Finset.univ.filter (fun c => Good s c)).card * 12 ^ 48 :=
          Nat.mul_le_mul (hsub.trans hcardle) (Nat.pow_le_pow_right (by norm_num) hX48)
      _ = _ := by ring
  -- double counting
  have hsum : ∑ c : B → Fin 12, (F.filter (fun s => Good s c)).card =
      ∑ s ∈ F, (Finset.univ.filter (fun c => Good s c)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hex : ∃ c : B → Fin 12, F.card ≤ 12 ^ 48 * (F.filter (fun s => Good s c)).card := by
    by_contra hcon
    push_neg at hcon
    have hne : (Finset.univ : Finset (B → Fin 12)).Nonempty := Finset.univ_nonempty
    have h1 : ∑ c : B → Fin 12, 12 ^ 48 * (F.filter (fun s => Good s c)).card <
        ∑ _c : B → Fin 12, F.card := Finset.sum_lt_sum_of_nonempty hne (fun c _ => hcon c)
    have h2 : 12 ^ 48 * ∑ c : B → Fin 12, (F.filter (fun s => Good s c)).card =
        ∑ c : B → Fin 12, 12 ^ 48 * (F.filter (fun s => Good s c)).card := by rw [Finset.mul_sum]
    have h3 : F.card * 12 ^ B.card ≤ 12 ^ 48 * ∑ c : B → Fin 12, (F.filter (fun s => Good s c)).card := by
      rw [hsum, Finset.mul_sum]
      calc F.card * 12 ^ B.card = ∑ _s ∈ F, 12 ^ B.card := by simp
        _ ≤ _ := Finset.sum_le_sum claim
    have h4 : ∑ _c : B → Fin 12, F.card = F.card * 12 ^ B.card := by simp [mul_comm]
    omega
  obtain ⟨c, hc⟩ := hex
  refine ⟨col c, F.filter (fun s => Good s c), Finset.filter_subset _ _, hc, ?_⟩
  intro s hs
  exact (Finset.mem_filter.mp hs).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R1_H2_R1.H1 := colorLemma
