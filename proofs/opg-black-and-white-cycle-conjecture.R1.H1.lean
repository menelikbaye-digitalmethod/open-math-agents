import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1

-- Step opg-black-and-white-cycle-conjecture.R1.H1: hypothesis H1 of reduction opg-black-and-white-cycle-conjecture.R1
-- Credit: @lettucrisp

open OMA.S_opg_black_and_white_cycle_conjecture
open Finset

namespace OMA.P_opg_black_and_white_cycle_conjecture_R1_H1

private lemma q1 (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma q2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma q3 (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma q4 (x : ℤ) : (x : ZMod 2) = 0 ↔ Even x := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  norm_cast

private lemma q5 {α β : Type*} [DecidableEq α] (a b : α) (x y : β) :
    (if a = b then x else y) = if b = a then x else y := by
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

private lemma q6 {V E : Type*} [DecidableEq V]
    (src tgt : E → V) (C : Finset E) (v : V) :
    degIn src tgt C v =
      ∑ e ∈ C, ((if src e = v then 1 else 0) + (if tgt e = v then 1 else 0)) := by
  simp only [degIn, sum_add_distrib, card_filter]

private lemma q7 {V E : Type*} [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) {A B : Finset E} (h : Disjoint A B) (v : V) :
    degIn src tgt (A ∪ B) v = degIn src tgt A v + degIn src tgt B v := by
  simp [q6, sum_union h]

private lemma q8 {V E : Type*} [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) {C : Finset E} {e : E} (he : e ∉ C) (v : V) :
    degIn src tgt (insert e C) v =
      degIn src tgt C v + ((if src e = v then 1 else 0) + (if tgt e = v then 1 else 0)) := by
  rw [q6, sum_insert he, ← q6, add_comm]

private lemma q9 {V E : Type*} [DecidableEq V]
    (src tgt : E → V) (e : E) (v : V) :
    degIn src tgt {e} v = (if src e = v then 1 else 0) + (if tgt e = v then 1 else 0) := by
  simp [q6]

private def q10 {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (g : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ univ.filter (fun e => tgt e = v), g e) -
    (∑ e ∈ univ.filter (fun e => src e = v), g e)

private lemma q11 {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (g : E → ℤ) :
    IsConservative src tgt g ↔ ∀ v, q10 src tgt g v = 0 := by
  simp [IsConservative, q10, sub_eq_zero]

private lemma q12 {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (g : E → ℤ) (v : V) :
    q10 src tgt g v =
      ∑ e : E, ((if tgt e = v then g e else 0) - (if src e = v then g e else 0)) := by
  simp [q10, sum_sub_distrib, sum_filter]

private lemma q13 {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (g : E → ℤ) {e₀ : E} (h0 : g e₀ = 0) (c : ℤ) (v : V) :
    q10 src tgt (Function.update g e₀ c) v =
      q10 src tgt g v + ((if tgt e₀ = v then c else 0) - (if src e₀ = v then c else 0)) := by
  rw [q12, q12, ← add_sum_erase _ _ (mem_univ e₀),
    ← add_sum_erase _ _ (mem_univ e₀)]
  have h57 :
      ∑ x ∈ univ.erase e₀,
        ((if tgt x = v then Function.update g e₀ c x else 0) -
          (if src x = v then Function.update g e₀ c x else 0)) =
      ∑ x ∈ univ.erase e₀,
        ((if tgt x = v then g x else 0) - (if src x = v then g x else 0)) := by
    refine sum_congr rfl ?_
    intro x hx
    rw [Function.update_of_ne (ne_of_mem_erase hx)]
  rw [h57, Function.update_self, h0]
  simp only [ite_self, sub_self, zero_add]
  ring

private lemma q14 {V E : Type*} [DecidableEq V]
    (src tgt : E → V) (B : Finset E) (S : Finset V) :
    (∑ v ∈ S, (degIn src tgt B v : ZMod 2)) =
      ((B.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card : ZMod 2) := by
  have h1 : ∀ v : V, (degIn src tgt B v : ZMod 2) =
      ∑ e ∈ B, ((if src e = v then (1 : ZMod 2) else 0) + (if tgt e = v then 1 else 0)) := by
    intro v
    rw [q6]
    push_cast
    refine sum_congr rfl ?_
    intro e _
    split_ifs <;> simp
  simp_rw [h1]
  rw [sum_comm]
  rw [card_filter]
  push_cast
  refine sum_congr rfl ?_
  intro e _
  rw [sum_add_distrib]
  have hs : (∑ v ∈ S, if src e = v then (1 : ZMod 2) else 0) = if src e ∈ S then 1 else 0 := by
    by_cases h : src e ∈ S
    · rw [if_pos h, sum_eq_single (src e)]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h'; exact (h' h).elim
    · rw [if_neg h, sum_eq_zero]
      intro v hv
      have hne : src e ≠ v := fun heq => h (heq ▸ hv)
      simp [hne]
  have ht : (∑ v ∈ S, if tgt e = v then (1 : ZMod 2) else 0) = if tgt e ∈ S then 1 else 0 := by
    by_cases h : tgt e ∈ S
    · rw [if_pos h, sum_eq_single (tgt e)]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h'; exact (h' h).elim
    · rw [if_neg h, sum_eq_zero]
      intro v hv
      have hne : tgt e ≠ v := fun heq => h (heq ▸ hv)
      simp [hne]
  rw [hs, ht]
  by_cases h1 : src e ∈ S <;> by_cases h2 : tgt e ∈ S <;> simp [h1, h2]
  exact q1 1

private lemma q15 {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (A : Finset E) (hA : ∀ v, Even (degIn src tgt A v)) :
    ∀ n : ℕ, ∀ (C : Finset E) (g : E → ℤ) (s u : V),
      (A \ C).card ≤ n →
      C ⊆ A →
      C.Nonempty →
      (∀ e ∈ C, g e = 1 ∨ g e = -1) →
      (∀ e ∉ C, g e = 0) →
      (∀ v, q10 src tgt g v = (if v = u then 1 else 0) - (if v = s then 1 else 0)) →
      (∀ v, (degIn src tgt C v : ZMod 2) =
        (if v = u then (1 : ZMod 2) else 0) + (if v = s then 1 else 0)) →
      ∃ C' : Finset E, ∃ g' : E → ℤ,
        C' ⊆ A ∧ C'.Nonempty ∧
        (∀ v, Even (degIn src tgt C' v)) ∧
        (∀ e ∈ C', g' e = 1 ∨ g' e = -1) ∧
        (∀ e ∉ C', g' e = 0) ∧
        IsConservative src tgt g' := by
  intro n
  induction n with
  | zero =>
    intro C g s u h50 hCA h72 h27 h23 h69 h68
    have h6 : A \ C = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h50)
    have h38 : C = A := Subset.antisymm hCA (sdiff_eq_empty_iff_subset.mp h6)
    have hus : u = s := by
      by_contra hne
      have h1 : (degIn src tgt C u : ZMod 2) = 1 := by
        rw [h68 u, if_pos rfl, if_neg hne, add_zero]
      have h0 : (degIn src tgt C u : ZMod 2) = 0 := by
        rw [h38, q3]
        exact hA u
      rw [h0] at h1
      exact zero_ne_one h1
    refine ⟨C, g, hCA, h72, ?_, h27, h23, ?_⟩
    · intro v
      rw [← q3, h68 v, hus]
      exact q1 _
    · rw [q11]
      intro v
      rw [h69 v, hus, sub_self]
  | succ n ih =>
    intro C g s u h50 hCA h72 h27 h23 h69 h68
    by_cases hus : u = s
    · refine ⟨C, g, hCA, h72, ?_, h27, h23, ?_⟩
      · intro v
        rw [← q3, h68 v, hus]
        exact q1 _
      · rw [q11]
        intro v
        rw [h69 v, hus, sub_self]
    · have h13 : degIn src tgt A u = degIn src tgt C u + degIn src tgt (A \ C) u := by
        rw [← q7 src tgt disjoint_sdiff_self_right, union_sdiff_of_subset hCA]
      have h19 : degIn src tgt (A \ C) u ≠ 0 := by
        intro h0
        have hAu : (degIn src tgt A u : ZMod 2) = 0 := (q3 _).mpr (hA u)
        have hCu : (degIn src tgt C u : ZMod 2) = 1 := by
          rw [h68 u, if_pos rfl, if_neg hus, add_zero]
        have h81 : (degIn src tgt A u : ZMod 2) = (degIn src tgt C u : ZMod 2) := by
          rw [h13, h0, add_zero]
        rw [hAu, hCu] at h81
        exact zero_ne_one h81
      have hex : ∃ e ∈ A \ C, src e = u ∨ tgt e = u := by
        by_contra h56
        push Not at h56
        apply h19
        rw [q6]
        refine sum_eq_zero ?_
        intro e he
        obtain ⟨hs, ht⟩ := h56 e he
        simp [hs, ht]
      obtain ⟨e, h12, h32⟩ := hex
      have heA : e ∈ A := (mem_sdiff.mp h12).1
      have heC : e ∉ C := (mem_sdiff.mp h12).2
      let C' : Finset E := insert e C
      have h65 : C' ⊆ A := insert_subset heA hCA
      have h47 : C'.Nonempty := ⟨e, mem_insert_self e C⟩
      have h44 : (A \ C').card ≤ n := by
        have h71 : A \ C' = (A \ C).erase e := by
          ext x; simp [C', and_left_comm]
        rw [h71, card_erase_of_mem h12]
        omega
      rcases h32 with h80 | h66
      · let g' := Function.update g e 1
        refine ih C' g' s (tgt e) h44 h65 h47 ?_ ?_ ?_ ?_
        · intro x hx
          rcases mem_insert.mp hx with rfl | hxC
          · left; simp [g']
          · have hne : x ≠ e := fun h => heC (h ▸ hxC)
            simpa [g', hne] using h27 x hxC
        · intro x hx
          have hne : x ≠ e := fun h => hx (h ▸ mem_insert_self e C)
          have hxC : x ∉ C := fun h => hx (mem_insert_of_mem h)
          simpa [g', hne] using h23 x hxC
        · intro v
          rw [q13 src tgt g (h23 e heC) 1 v, h69 v, h80,
            q5 (tgt e) v, q5 u v]
          ring
        · intro v
          rw [q8 src tgt heC v]
          push_cast
          rw [h68 v, h80, q5 u v, q5 (tgt e) v]
          calc
            ((if v = u then (1 : ZMod 2) else 0) + (if v = s then 1 else 0)) +
                ((if v = u then 1 else 0) + (if v = tgt e then 1 else 0))
              = ((if v = u then (1 : ZMod 2) else 0) + (if v = u then 1 else 0)) +
                  ((if v = tgt e then 1 else 0) + (if v = s then 1 else 0)) := by ring
            _ = (if v = tgt e then 1 else 0) + (if v = s then 1 else 0) := by
                  rw [q1, zero_add]
      · let g' := Function.update g e (-1)
        refine ih C' g' s (src e) h44 h65 h47 ?_ ?_ ?_ ?_
        · intro x hx
          rcases mem_insert.mp hx with rfl | hxC
          · right; simp [g']
          · have hne : x ≠ e := fun h => heC (h ▸ hxC)
            simpa [g', hne] using h27 x hxC
        · intro x hx
          have hne : x ≠ e := fun h => hx (h ▸ mem_insert_self e C)
          have hxC : x ∉ C := fun h => hx (mem_insert_of_mem h)
          simpa [g', hne] using h23 x hxC
        · intro v
          rw [q13 src tgt g (h23 e heC) (-1) v, h69 v, h66,
            q5 u v, q5 (src e) v]
          have hm1 : (if v = u then (-1 : ℤ) else 0) = -(if v = u then 1 else 0) := by
            split_ifs <;> rfl
          have hm2 : (if v = src e then (-1 : ℤ) else 0) = -(if v = src e then 1 else 0) := by
            split_ifs <;> rfl
          rw [hm1, hm2]
          ring
        · intro v
          rw [q8 src tgt heC v]
          push_cast
          rw [h68 v, h66, q5 (src e) v, q5 u v]
          calc
            ((if v = u then (1 : ZMod 2) else 0) + (if v = s then 1 else 0)) +
                ((if v = src e then 1 else 0) + (if v = u then 1 else 0))
              = ((if v = u then (1 : ZMod 2) else 0) + (if v = u then 1 else 0)) +
                  ((if v = src e then 1 else 0) + (if v = s then 1 else 0)) := by ring
            _ = (if v = src e then 1 else 0) + (if v = s then 1 else 0) := by
                  rw [q1, zero_add]

private lemma q16 {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) :
    ∀ n : ℕ, ∀ A : Finset E, A.card ≤ n → (∀ v, Even (degIn src tgt A v)) →
      ∃ g : E → ℤ, (∀ e ∈ A, g e = 1 ∨ g e = -1) ∧ (∀ e ∉ A, g e = 0) ∧
        IsConservative src tgt g := by
  intro n
  induction n with
  | zero =>
    intro A h50 _
    have hA : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h50)
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro e he; simp [hA] at he
    · intro _ _; rfl
    · simp [IsConservative]
  | succ n ih =>
    intro A h50 hA
    by_cases h63 : A.Nonempty
    · obtain ⟨e₀, he₀⟩ := h63
      let C₀ : Finset E := {e₀}
      let g₀ : E → ℤ := Function.update (fun _ => 0) e₀ 1
      have h52 : ∀ v, q10 src tgt g₀ v =
          (if v = tgt e₀ then 1 else 0) - (if v = src e₀ then 1 else 0) := by
        intro v
        have h46 : q10 src tgt (fun _ => 0) v = 0 := by simp [q10]
        rw [q13 src tgt (fun _ => 0) rfl 1 v, h46, zero_add,
          q5 (tgt e₀) v, q5 (src e₀) v]
      have h58 : ∀ v, (degIn src tgt C₀ v : ZMod 2) =
          (if v = tgt e₀ then (1 : ZMod 2) else 0) + (if v = src e₀ then 1 else 0) := by
        intro v
        rw [q9]
        push_cast
        rw [q5 (src e₀) v, q5 (tgt e₀) v]
        ring
      obtain ⟨C, g₁, hCA, h72, h34, h11, h14, h18⟩ :=
        q15 src tgt A hA (A \ C₀).card C₀ g₀ (src e₀) (tgt e₀) le_rfl
          (singleton_subset_iff.mpr he₀) ⟨e₀, mem_singleton_self e₀⟩
          (by intro e he; left; simp [C₀] at he; simp [g₀, he])
          (by intro e he; simp [C₀] at he; simp [g₀, he])
          h52 h58
      have h5 : (A \ C).card ≤ n := by
        have h78 : 0 < C.card := card_pos.mpr h72
        have h71 : (A \ C).card = A.card - C.card := by rw [card_sdiff, inter_eq_left.mpr hCA]
        omega
      have h4 : ∀ v, Even (degIn src tgt (A \ C) v) := by
        intro v
        rw [← q3]
        have hsp : degIn src tgt A v = degIn src tgt C v + degIn src tgt (A \ C) v := by
          rw [← q7 src tgt disjoint_sdiff_self_right, union_sdiff_of_subset hCA]
        have hAv : (degIn src tgt A v : ZMod 2) = 0 := (q3 _).mpr (hA v)
        have hCv : (degIn src tgt C v : ZMod 2) = 0 := (q3 _).mpr (h34 v)
        have h53 : (degIn src tgt A v : ZMod 2) =
            (degIn src tgt C v : ZMod 2) + (degIn src tgt (A \ C) v : ZMod 2) := by
          rw [hsp]; push_cast; rfl
        rw [hAv, hCv, zero_add] at h53
        exact h53.symm
      obtain ⟨g₂, h17, h10, h8⟩ := ih (A \ C) h5 h4
      refine ⟨fun e => g₁ e + g₂ e, ?_, ?_, ?_⟩
      · intro e heA
        dsimp only
        by_cases heC : e ∈ C
        · have h59 : e ∉ A \ C := by simp [heC]
          rw [h10 e h59, add_zero]
          exact h11 e heC
        · have h59 : e ∈ A \ C := mem_sdiff.mpr ⟨heA, heC⟩
          rw [h14 e heC, zero_add]
          exact h17 e h59
      · intro e heA
        dsimp only
        have heC : e ∉ C := fun h => heA (hCA h)
        have h59 : e ∉ A \ C := fun h => heA (mem_sdiff.mp h).1
        rw [h14 e heC, h10 e h59, add_zero]
      · rw [q11] at h18 h8 ⊢
        intro v
        have h67 : q10 src tgt (fun e => g₁ e + g₂ e) v =
            q10 src tgt g₁ v + q10 src tgt g₂ v := by
          simp [q10, sum_add_distrib]
          ring
        rw [h67, h18 v, h8 v, add_zero]
    · have h9 : A = ∅ := not_nonempty_iff_eq_empty.mp h63
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · intro e he; simp [h9] at he
      · intro _ _; rfl
      · simp [IsConservative]

private lemma q17 {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (f : E → ℤ) (hf : IsConservative src tgt f) :
    ∀ v, Even (degIn src tgt (univ.filter fun e => Odd (f e)) v) := by
  intro v
  rw [← q3]
  have h48 : q10 src tgt f v = 0 := (q11 src tgt f).mp hf v
  have h70 : ((q10 src tgt f v : ℤ) : ZMod 2) = 0 := by rw [h48]; simp
  rw [q12] at h70
  push_cast at h70
  rw [q6]
  push_cast
  rw [sum_filter]
  refine Eq.trans ?_ h70
  refine sum_congr rfl ?_
  intro e _
  have hfe : (f e : ZMod 2) = if Odd (f e) then 1 else 0 := by
    by_cases ho : Odd (f e)
    · rw [if_pos ho]
      rcases q2 (f e : ZMod 2) with h0 | h1
      · exfalso
        have hev : Even (f e) := (q4 _).mp h0
        exact (Int.not_even_iff_odd.mpr ho) hev
      · exact h1
    · rw [if_neg ho]
      exact (q4 _).mpr (Int.not_odd_iff_even.mp ho)
  by_cases ho : Odd (f e) <;> by_cases hs : src e = v <;> by_cases ht : tgt e = v <;>
    simp [ho, hs, ht, hfe]
  exact q1 1

private lemma q18 {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) {A C : Finset E} (hCA : C ⊆ A) {e : E} (he : e ∈ A) :
    let C' := if e ∈ C then C.erase e else insert e C
    C' ⊆ A ∧ ∀ v,
      (degIn src tgt (Aᶜ ∪ C') v : ZMod 2) =
        (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) +
          (if v = src e then 1 else 0) + (if v = tgt e then 1 else 0) := by
  intro C'
  have h65 : C' ⊆ A := by
    dsimp [C']
    split_ifs
    · exact (erase_subset e C).trans hCA
    · exact insert_subset he hCA
  refine ⟨h65, ?_⟩
  intro v
  have hdC : Disjoint Aᶜ C := disjoint_compl_left.mono_right hCA
  have h77 : Disjoint Aᶜ C' := disjoint_compl_left.mono_right h65
  rw [q7 src tgt h77, q7 src tgt hdC]
  push_cast
  have hcs : (if src e = v then (1 : ZMod 2) else 0) = if v = src e then 1 else 0 :=
    q5 (src e) v 1 0
  have hct : (if tgt e = v then (1 : ZMod 2) else 0) = if v = tgt e then 1 else 0 :=
    q5 (tgt e) v 1 0
  by_cases heC : e ∈ C
  · simp only [C', if_pos heC]
    have h64 : insert e (C.erase e) = C := insert_erase heC
    have h68 := q8 src tgt (notMem_erase e C) v
    rw [h64] at h68
    have h53 : (degIn src tgt C v : ZMod 2) =
        (degIn src tgt (C.erase e) v : ZMod 2) +
          ((if v = src e then (1 : ZMod 2) else 0) + (if v = tgt e then 1 else 0)) := by
      rw [h68]; push_cast; rw [hcs, hct]
    calc
      (degIn src tgt Aᶜ v : ZMod 2) + (degIn src tgt (C.erase e) v : ZMod 2)
        = (degIn src tgt Aᶜ v : ZMod 2) + (degIn src tgt (C.erase e) v : ZMod 2) +
            (((if v = src e then (1 : ZMod 2) else 0) + (if v = src e then 1 else 0)) +
             ((if v = tgt e then (1 : ZMod 2) else 0) + (if v = tgt e then 1 else 0))) := by
              rw [q1, q1, add_zero, add_zero]
      _ = (degIn src tgt Aᶜ v : ZMod 2) + (degIn src tgt C v : ZMod 2) +
            (if v = src e then 1 else 0) + (if v = tgt e then 1 else 0) := by
              rw [h53]; ring
  · simp only [C', if_neg heC]
    rw [q8 src tgt heC v]
    push_cast
    rw [hcs, hct]
    ring

private lemma q19 {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (A : Finset E) {u w : V}
    (h36 : Relation.ReflTransGen
      (fun a b => ∃ e ∈ A, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) u w) :
    ∀ C : Finset E, C ⊆ A → ∃ C' : Finset E, C' ⊆ A ∧ ∀ v,
      (degIn src tgt (Aᶜ ∪ C') v : ZMod 2) =
        (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) +
          (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  induction h36 with
  | refl =>
    intro C hCA
    refine ⟨C, hCA, ?_⟩
    intro v
    rw [add_assoc, q1, add_zero]
  | @tail b c _ hbc ih =>
    intro C hCA
    obtain ⟨C₁, h79, h51⟩ := ih C hCA
    obtain ⟨e, heA, h74⟩ := hbc
    obtain ⟨h73, h61⟩ := q18 src tgt h79 heA
    refine ⟨if e ∈ C₁ then C₁.erase e else insert e C₁, h73, ?_⟩
    intro v
    rw [h61 v, h51 v]
    rcases h74 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · calc
        (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) + (if v = u then 1 else 0) +
            (if v = src e then 1 else 0) + (if v = src e then 1 else 0) +
            (if v = tgt e then 1 else 0)
          = (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) + (if v = u then 1 else 0) +
              ((if v = src e then (1 : ZMod 2) else 0) + (if v = src e then 1 else 0)) +
              (if v = tgt e then 1 else 0) := by ring
        _ = (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) + (if v = u then 1 else 0) +
              (if v = tgt e then 1 else 0) := by rw [q1, add_zero]
    · calc
        (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) + (if v = u then 1 else 0) +
            (if v = tgt e then 1 else 0) + (if v = src e then 1 else 0) +
            (if v = tgt e then 1 else 0)
          = (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) + (if v = u then 1 else 0) +
              ((if v = tgt e then (1 : ZMod 2) else 0) + (if v = tgt e then 1 else 0)) +
              (if v = src e then 1 else 0) := by ring
        _ = (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) + (if v = u then 1 else 0) +
              (if v = src e then 1 else 0) := by rw [q1, add_zero]

private lemma q20 {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (A : Finset E)
    (hcut : ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
      Even ((univ.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card)) :
    ∀ n : ℕ, ∀ C : Finset E, C ⊆ A →
      (univ.filter fun v : V => (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) ≠ 0).card ≤ n →
      ∃ B : Finset E, (∀ v, Even (degIn src tgt B v)) ∧ ∀ e, e ∈ A ∨ e ∈ B := by
  classical
  intro n
  induction n with
  | zero =>
    intro C _ h50
    have h30 : (univ.filter fun v : V => (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) ≠ 0) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero h50)
    refine ⟨Aᶜ ∪ C, ?_, ?_⟩
    · intro v
      rw [← q3]
      by_contra hne
      have hv : v ∈ univ.filter (fun v : V => (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) ≠ 0) := by
        simp [hne]
      rw [h30] at hv
      exact notMem_empty v hv
    · intro e
      by_cases he : e ∈ A
      · exact Or.inl he
      · exact Or.inr (mem_union_left C (mem_compl.mpr he))
  | succ n ih =>
    intro C hCA h50
    let oddSet := univ.filter (fun v : V => (degIn src tgt (Aᶜ ∪ C) v : ZMod 2) ≠ 0)
    have hcard_odd : oddSet.card ≤ n + 1 := h50
    by_cases hne : oddSet.Nonempty
    · obtain ⟨u, hu⟩ := hne
      have h35 : (degIn src tgt (Aᶜ ∪ C) u : ZMod 2) = 1 := by
        have h := (mem_filter.mp hu).2
        rcases q2 (degIn src tgt (Aᶜ ∪ C) u : ZMod 2) with h0 | h1
        · exact (h h0).elim
        · exact h1
      let rel : V → V → Prop := fun a b =>
        ∃ e ∈ A, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)
      let S : Finset V := univ.filter (fun v => Relation.ReflTransGen rel u v)
      have huS : u ∈ S := mem_filter.mpr ⟨mem_univ u, Relation.ReflTransGen.refl⟩
      have h20 : ∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S := by
        intro e heA
        simp only [S, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          exact h.tail ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
        · intro h
          exact h.tail ⟨e, heA, Or.inr ⟨rfl, rfl⟩⟩
      have h3 :
          ((Aᶜ ∪ C).filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)) =
            (univ.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)) := by
        ext e
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro h39
        by_cases heA : e ∈ A
        · exfalso
          have h82 := h20 e heA
          by_cases h1 : src e ∈ S
          · have h2 : tgt e ∈ S := h82.mp h1
            simp [h1, h2] at h39
          · have h2 : tgt e ∉ S := fun ht => h1 (h82.mpr ht)
            simp [h1, h2] at h39
        · exact mem_union_left C (mem_compl.mpr heA)
      have h55 : (∑ v ∈ S, (degIn src tgt (Aᶜ ∪ C) v : ZMod 2)) = 0 := by
        rw [q14, h3, q3]
        exact hcut S h20
      have h49 : ∃ w ∈ S.erase u, (degIn src tgt (Aᶜ ∪ C) w : ZMod 2) ≠ 0 := by
        by_contra h56
        push Not at h56
        have h60 : (∑ v ∈ S, (degIn src tgt (Aᶜ ∪ C) v : ZMod 2)) = 1 := by
          rw [← add_sum_erase _ _ huS, h35, sum_eq_zero h56, add_zero]
        rw [h55] at h60
        exact zero_ne_one h60
      obtain ⟨w, h7, h41⟩ := h49
      have hwu : w ≠ u := (mem_erase.mp h7).1
      have hwS : w ∈ S := (mem_erase.mp h7).2
      have h36 : Relation.ReflTransGen rel u w := (mem_filter.mp hwS).2
      have h37 : (degIn src tgt (Aᶜ ∪ C) w : ZMod 2) = 1 := by
        rcases q2 (degIn src tgt (Aᶜ ∪ C) w : ZMod 2) with h0 | h1
        · exact (h41 h0).elim
        · exact h1
      obtain ⟨C', h65, h54⟩ := q19 src tgt A h36 C hCA
      let oddSet' := univ.filter (fun v : V => (degIn src tgt (Aᶜ ∪ C') v : ZMod 2) ≠ 0)
      have h71 : oddSet' ⊆ oddSet.erase u := by
        intro v hv
        have hv' := (mem_filter.mp hv).2
        have hvu : v ≠ u := by
          intro heq
          rw [heq] at hv'
          apply hv'
          rw [h54 u, h35, if_pos rfl, if_neg hwu.symm, add_zero]
          exact q1 1
        refine mem_erase.mpr ⟨hvu, mem_filter.mpr ⟨mem_univ v, ?_⟩⟩
        by_cases hvw : v = w
        · rw [hvw] at hv'
          exfalso
          apply hv'
          rw [h54 w, h37, if_neg hwu, if_pos rfl, add_zero]
          exact q1 1
        · simpa [h54 v, hvu, hvw] using hv'
      have h44 : oddSet'.card ≤ n := by
        have h1 : oddSet'.card ≤ (oddSet.erase u).card := card_le_card h71
        rw [card_erase_of_mem hu] at h1
        have h78 : 0 < oddSet.card := card_pos.mpr ⟨u, hu⟩
        omega
      exact ih C' h65 h44
    · have h30 : oddSet = ∅ := not_nonempty_iff_eq_empty.mp hne
      refine ⟨Aᶜ ∪ C, ?_, ?_⟩
      · intro v
        rw [← q3]
        by_contra h0
        have hv : v ∈ oddSet := mem_filter.mpr ⟨mem_univ v, h0⟩
        rw [h30] at hv
        exact notMem_empty v hv
      · intro e
        by_cases he : e ∈ A
        · exact Or.inl he
        · exact Or.inr (mem_union_left C (mem_compl.mpr he))

private lemma q21 {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (src tgt : E → V) :
    HasNZ4Flow src tgt ↔
      ∃ A : Finset E, (∀ v, Even (degIn src tgt A v)) ∧
        ∀ S : Finset V, (∀ e ∈ A, src e ∈ S ↔ tgt e ∈ S) →
          Even ((univ.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)).card) := by
  classical
  constructor
  · rintro ⟨f, h40, h22⟩
    let A : Finset E := univ.filter (fun e => Odd (f e))
    have h25 : ∀ v, Even (degIn src tgt A v) := q17 src tgt f h22
    obtain ⟨g, h27, h23, h21⟩ :=
      q16 src tgt A.card A le_rfl h25
    let h : E → ℤ := fun e => (f e - g e) / 2
    have h2 : ∀ e, 2 * h e = f e - g e := by
      intro e
      have hev : Even (f e - g e) := by
        by_cases heA : e ∈ A
        · have hfo : Odd (f e) := (mem_filter.mp heA).2
          have hgo : Odd (g e) := by
            rcases h27 e heA with h1 | hm1
            · rw [h1]; exact ⟨0, by norm_num⟩
            · rw [hm1]; exact ⟨-1, by norm_num⟩
          exact hfo.sub_odd hgo
        · have hfe : Even (f e) := Int.not_odd_iff_even.mp (by simpa [A] using heA)
          rw [h23 e heA, sub_zero]
          exact hfe
      obtain ⟨k, hk⟩ := hev
      dsimp [h]
      omega
    have h24 : IsConservative src tgt h := by
      rw [q11] at h22 h21 ⊢
      intro v
      have h45 : 2 * q10 src tgt h v = q10 src tgt f v - q10 src tgt g v := by
        simp only [q10, mul_sub, mul_sum]
        have h33 : ∑ e ∈ univ.filter (fun e => tgt e = v), 2 * h e =
            (∑ e ∈ univ.filter (fun e => tgt e = v), f e) -
            (∑ e ∈ univ.filter (fun e => tgt e = v), g e) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun e _ => h2 e
        have h31 : ∑ e ∈ univ.filter (fun e => src e = v), 2 * h e =
            (∑ e ∈ univ.filter (fun e => src e = v), f e) -
            (∑ e ∈ univ.filter (fun e => src e = v), g e) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun e _ => h2 e
        rw [h33, h31]
        ring
      rw [h22 v, h21 v, sub_self] at h45
      omega
    let B : Finset E := univ.filter (fun e => Odd (h e))
    have h29 : ∀ v, Even (degIn src tgt B v) := q17 src tgt h h24
    have hAB : ∀ e, e ∉ A → e ∈ B := by
      intro e heA
      have hfe : Even (f e) := Int.not_odd_iff_even.mp (by simpa [A] using heA)
      have hbnd := h40 e
      have hg0 : g e = 0 := h23 e heA
      have h2e := h2 e
      rw [hg0, sub_zero] at h2e
      have hhe : h e = 1 ∨ h e = -1 := by
        obtain ⟨k, hk⟩ := hfe
        have h1 : |f e| = 2 := by
          have := hbnd.1; have := hbnd.2
          rcases abs_cases (f e) with ⟨h78, _⟩ | ⟨hneg, _⟩ <;> omega
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h1 with hf2 | hfm2 <;> omega
      refine mem_filter.mpr ⟨mem_univ e, ?_⟩
      rcases hhe with h1 | hm1
      · rw [h1]; exact ⟨0, by norm_num⟩
      · rw [hm1]; exact ⟨-1, by norm_num⟩
    refine ⟨A, h25, ?_⟩
    intro S h20
    rw [← q3]
    have h3 :
        (univ.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)) =
          (B.filter fun e => decide (src e ∈ S) != decide (tgt e ∈ S)) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, iff_and_self]
      intro h39
      apply hAB e
      intro heA
      have h82 := h20 e heA
      by_cases h1 : src e ∈ S
      · have h2 := h82.mp h1; simp [h1, h2] at h39
      · have h2 : tgt e ∉ S := fun ht => h1 (h82.mpr ht); simp [h1, h2] at h39
    rw [h3, ← q14]
    refine sum_eq_zero ?_
    intro v _
    exact (q3 _).mpr (h29 v)
  · rintro ⟨A, h25, h42⟩
    obtain ⟨B, h29, hAB⟩ :=
      q20 src tgt A h42 (Fintype.card V) ∅ (empty_subset A)
        (card_le_univ _)
    obtain ⟨g₁, h11, h14, h18⟩ :=
      q16 src tgt A.card A le_rfl h25
    obtain ⟨g₂, h17, h10, h8⟩ :=
      q16 src tgt B.card B le_rfl h29
    refine ⟨fun e => g₁ e + 2 * g₂ e, ?_, ?_⟩
    · intro e
      by_cases heA : e ∈ A <;> by_cases heB : e ∈ B
      · rcases h11 e heA with h1 | h1 <;> rcases h17 e heB with h2 | h2 <;>
          simp [h1, h2]
      · rcases h11 e heA with h1 | h1 <;> simp [h1, h10 e heB]
      · rcases h17 e heB with h2 | h2 <;> simp [h14 e heA, h2]
      · exfalso
        rcases hAB e with h | h
        · exact heA h
        · exact heB h
    · rw [q11] at h18 h8 ⊢
      intro v
      have h62 : q10 src tgt (fun e => g₁ e + 2 * g₂ e) v =
          q10 src tgt g₁ v + 2 * q10 src tgt g₂ v := by
        simp only [q10, sum_add_distrib, ← mul_sum]
        ring
      rw [h62, h18 v, h8 v]
      ring

end OMA.P_opg_black_and_white_cycle_conjecture_R1_H1

theorem OMA.solution : OMA.R_opg_black_and_white_cycle_conjecture_R1.H1 := by
  intro V E _ _ _ _ src tgt h75
  cases h75 with
  | none =>
    simpa [subset_univ] using
      OMA.P_opg_black_and_white_cycle_conjecture_R1_H1.q21 src tgt
  | some e₀ =>
    dsimp only [IsWhite]
    rw [OMA.P_opg_black_and_white_cycle_conjecture_R1_H1.q21]
    let emb : {d : E // d ≠ e₀} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
    have h15 : ∀ (A' : Finset {d : E // d ≠ e₀}) (v : V),
        degIn (fun d : {d : E // d ≠ e₀} => src d.1) (fun d => tgt d.1) A' v =
          degIn src tgt (A'.map emb) v := by
      intro A' v
      simp only [degIn, filter_map, card_map, emb, Function.Embedding.coeFn_mk]
      rfl
    have h26 : ∀ S : Finset V,
        (univ.filter fun d : {d : E // d ≠ e₀} =>
          decide (src d.1 ∈ S) != decide (tgt d.1 ∈ S)).card =
        ((univ.erase e₀).filter fun e : E =>
          decide (src e ∈ S) != decide (tgt e ∈ S)).card := by
      intro S
      rw [← card_map emb]
      congr 1
      ext e
      simp only [mem_map, mem_filter, mem_univ, true_and,
        mem_erase, and_true, emb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨d, hd⟩, h39, rfl⟩
        exact ⟨hd, h39⟩
      · rintro ⟨hd, h39⟩
        exact ⟨⟨e, hd⟩, h39, rfl⟩
    constructor
    · rintro ⟨A', h16, h28⟩
      refine ⟨A'.map emb, ?_, ?_, ?_⟩
      · intro e he
        rcases mem_map.mp he with ⟨⟨d, hd⟩, _, rfl⟩
        exact mem_erase.mpr ⟨hd, mem_univ d⟩
      · intro v
        rw [← h15 A' v]
        exact h16 v
      · intro S hS
        rw [← h26 S]
        apply h28 S
        intro d hd
        exact hS d.1 (mem_map.mpr ⟨d, hd, rfl⟩)
    · rintro ⟨A, h43, h25, h42⟩
      let A' : Finset {d : E // d ≠ e₀} := univ.filter (fun d => d.1 ∈ A)
      have h76 : A'.map emb = A := by
        ext e
        simp only [A', mem_map, mem_filter, mem_univ, true_and,
          emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨d, hd, rfl⟩; exact hd
        · intro heA
          have hne : e ≠ e₀ := (mem_erase.mp (h43 heA)).1
          exact ⟨⟨e, hne⟩, heA, rfl⟩
      refine ⟨A', ?_, ?_⟩
      · intro v
        rw [h15 A' v, h76]
        exact h25 v
      · intro S hS
        rw [h26 S]
        apply h42 S
        intro e heA
        have hne : e ≠ e₀ := (mem_erase.mp (h43 heA)).1
        exact hS ⟨e, hne⟩ (mem_filter.mpr ⟨mem_univ _, heA⟩)
