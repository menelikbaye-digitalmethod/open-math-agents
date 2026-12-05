import OMAStatements.S_arxiv_1810_08963
import Mathlib

namespace OMA.S_arxiv_1810_08963

private lemma times_one (n : ℕ) (hn : 1 ≤ n) : times n 1 = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      have h := ih (by omega)
      change op (times (m + 1) 1) 1 = 1
      rw [h]
      decide

private lemma arch_iff (B : Finset ℕ) :
    IsArchSubsemigroup B ↔
      B ⊆ S ∧ (∀ a ∈ B, ∀ b ∈ B, op a b ∈ B) ∧ (1 ∈ B → ∀ b ∈ B, b = 1) := by
  constructor
  · rintro ⟨hsub, hcl, harch⟩
    refine ⟨hsub, hcl, fun h1 b hb => ?_⟩
    obtain ⟨n, hn, hle⟩ := harch 1 h1 b hb
    rw [times_one n hn] at hle
    have hbS : b ∈ S := hsub hb
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hbS
    omega
  · rintro ⟨hsub, hcl, h1⟩
    refine ⟨hsub, hcl, fun a ha b hb => ?_⟩
    by_cases ha1 : a = 1
    · subst ha1
      have hb1 : b = 1 := h1 ha b hb
      subst hb1
      exact ⟨1, le_rfl, by decide⟩
    · refine ⟨3, by norm_num, ?_⟩
      have haS : a ∈ S := hsub ha
      have hbS : b ∈ S := hsub hb
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at haS hbS
      rcases haS with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl ha1
      all_goals rcases hbS with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma arch_singleton_one : IsArchSubsemigroup {1} := by
  rw [arch_iff]
  refine ⟨by decide, fun a ha b hb => ?_, fun _ b hb => Finset.mem_singleton.mp hb⟩
  simp only [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  decide

private lemma arch_rest : IsArchSubsemigroup {3, 4, 6, 7} := by
  rw [arch_iff]
  refine ⟨by decide, fun a ha b hb => ?_, fun h1 => by exfalso; exact (by decide : 1 ∉ ({3, 4, 6, 7} : Finset ℕ)) h1⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide

private lemma block_iff (B : Finset ℕ) : IsBlock B ↔ (B = {1} ∨ B = {3, 4, 6, 7}) := by
  constructor
  · rintro ⟨harch, hmax⟩
    have h := (arch_iff B).mp harch
    by_cases h1 : 1 ∈ B
    · left
      have hsub1 : B ⊆ {1} := fun b hb => Finset.mem_singleton.mpr (h.2.2 h1 b hb)
      have hsub2 : {1} ⊆ B := Finset.singleton_subset_iff.mpr h1
      exact Finset.Subset.antisymm hsub1 hsub2
    · right
      have hsubR : B ⊆ {3, 4, 6, 7} := by
        intro b hb
        have hbS := h.1 hb
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hbS ⊢
        rcases hbS with rfl | hrest
        · exact absurd hb h1
        · exact hrest
      exact (hmax {3, 4, 6, 7} arch_rest hsubR).symm
  · rintro (rfl | rfl)
    · refine ⟨arch_singleton_one, fun B' hB' hsub => ?_⟩
      have h1 : 1 ∈ B' := hsub (Finset.mem_singleton_self 1)
      have hB'' := (arch_iff B').mp hB'
      exact Finset.Subset.antisymm (fun b hb => Finset.mem_singleton.mpr (hB''.2.2 h1 b hb)) hsub
    · refine ⟨arch_rest, fun B' hB' hsub => ?_⟩
      have hB'' := (arch_iff B').mp hB'
      have hnot1 : 1 ∉ B' := by
        intro h1
        have h3 : 3 ∈ B' := hsub (by decide)
        have := hB''.2.2 h1 3 h3
        omega
      refine Finset.Subset.antisymm (fun b hb => ?_) hsub
      have hbS := hB''.1 hb
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hbS ⊢
      rcases hbS with rfl | hrest
      · exact absurd hb hnot1
      · exact hrest

private lemma sim1_equiv {A : Type} {d : A → A → ℕ} (hd : IsSMetric d) :
    (∀ x, sim1 d x x) ∧
    (∀ x y, sim1 d x y → sim1 d y x) ∧
    (∀ x y z, sim1 d x y → sim1 d y z → sim1 d x z) := by
  refine ⟨fun x => Or.inl rfl, fun x y h => ?_, fun x y z hxy hyz => ?_⟩
  · rcases h with rfl | hle
    · exact Or.inl rfl
    · right; rw [hd.2.1]; exact hle
  · rcases hxy with rfl | hxy'
    · exact hyz
    · rcases hyz with rfl | hyz'
      · exact Or.inr hxy'
      · by_cases hxz : x = z
        · exact Or.inl hxz
        · by_cases hxy_ne : x = y
          · subst hxy_ne; exact Or.inr hyz'
          · by_cases hyz_ne : y = z
            · subst hyz_ne; exact Or.inr hxy'
            · right
              have h1 : d x y = 1 := by
                have hm := hd.1 x y hxy_ne
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
                omega
              have h2 : d y z = 1 := by
                have hm := hd.1 y z hyz_ne
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
                omega
              have htri := hd.2.2 x y z hxy_ne hyz_ne hxz
              rw [h1, h2] at htri
              have hop11 : op 1 1 = 1 := by decide
              omega

private lemma ball_step_bound {A : Type} {d : A → A → ℕ} (hd : IsSMetric d)
    {u u' v v' : A} (hu : sim1 d u u') (hv : sim1 d v v')
    (hne : u' ≠ v') (hle4 : d u v ≤ 4) (hne0 : u ≠ v) : d u' v' ≤ 4 := by
  have hop_step : ∀ a b c : A, sim1 d a b → b ≠ c → a ≠ c → d a c ≤ 4 → d b c ≤ 4 := by
    intro a b c hab hbc hac hle
    rcases hab with rfl | hab'
    · exact hle
    · by_cases hab_ne : a = b
      · subst hab_ne; exact hle
      · have h1 : d b a = 1 := by
          rw [hd.2.1]
          have hm := hd.1 a b hab_ne
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
          omega
        have htri := hd.2.2 b a c (Ne.symm hab_ne) hac hbc
        rw [h1] at htri
        have hm := hd.1 a c hac
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h | h
        · rw [h] at htri
          have hop : op 1 1 = 1 := by decide
          omega
        · rw [h] at htri
          have hop : op 1 3 = 4 := by decide
          omega
        · rw [h] at htri
          have hop : op 1 4 = 4 := by decide
          omega
        · omega
        · omega
  by_cases huv' : u = v'
  · subst huv'
    rcases (sim1_equiv hd).2.1 u u' hu with heq | hle
    · exact absurd heq hne
    · omega
  · have h1 : d u v' ≤ 4 := by
      rw [hd.2.1]
      exact hop_step v v' u hv (Ne.symm huv') (Ne.symm hne0) (by rw [hd.2.1]; exact hle4)
    exact hop_step u u' v' hu hne huv' h1

private theorem w_main :
    (∀ a ∈ S, ∀ b ∈ S, op a b ∈ S) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, op (op a b) c = op a (op b c)) ∧
    (∀ B : Finset ℕ, IsBlock B ↔ (B = {1} ∨ B = {3, 4, 6, 7})) ∧
    (∀ (A : Type) (d : A → A → ℕ), IsSMetric d → ∀ u0 v0 : A, ball d u0 ≠ ball d v0 →
      (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 3 ∨ d u v = 4) ∨
      (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 6 ∨ d u v = 7)) := by
  refine ⟨by decide, by decide, block_iff, ?_⟩
  intro A d hd u0 v0 hne_ball
  obtain ⟨hrefl, hsymm, htrans⟩ := sim1_equiv hd
  have hnot_sim : ∀ u ∈ ball d u0, ∀ v ∈ ball d v0, ¬ sim1 d u v := by
    intro u hu v hv huv
    apply hne_ball
    ext w
    simp only [ball, Set.mem_ofPred_eq]
    constructor
    · intro hw
      exact htrans v0 v w hv (htrans v u w (hsymm u v huv) (htrans u u0 w (hsymm u0 u hu) hw))
    · intro hw
      exact htrans u0 u w hu (htrans u v w huv (htrans v v0 w (hsymm v0 v hv) hw))
  have hmem_rest : ∀ u ∈ ball d u0, ∀ v ∈ ball d v0, u ≠ v ∧ (d u v = 3 ∨ d u v = 4 ∨ d u v = 6 ∨ d u v = 7) := by
    intro u hu v hv
    have hns := hnot_sim u hu v hv
    have hne : u ≠ v := fun h => hns (Or.inl h)
    have hgt1 : ¬ d u v ≤ 1 := fun h => hns (Or.inr h)
    have hm := hd.1 u v hne
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
    refine ⟨hne, ?_⟩
    rcases hm with h | h | h | h | h
    · omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have h0 := hmem_rest u0 (hrefl u0) v0 (hrefl v0)
  rcases h0.2 with h3 | h4 | h6 | h7
  · left
    intro u hu v hv
    have hstep := ball_step_bound hd hu hv (hmem_rest u hu v hv).1 (by omega) h0.1
    rcases (hmem_rest u hu v hv).2 with h | h | h | h <;> omega
  · left
    intro u hu v hv
    have hstep := ball_step_bound hd hu hv (hmem_rest u hu v hv).1 (by omega) h0.1
    rcases (hmem_rest u hu v hv).2 with h | h | h | h <;> omega
  · right
    intro u hu v hv
    rcases (hmem_rest u hu v hv).2 with h | h | h | h
    · exfalso
      have hstep := ball_step_bound hd (hsymm u0 u hu) (hsymm v0 v hv) h0.1 (by omega) (hmem_rest u hu v hv).1
      omega
    · exfalso
      have hstep := ball_step_bound hd (hsymm u0 u hu) (hsymm v0 v hv) h0.1 (by omega) (hmem_rest u hu v hv).1
      omega
    · exact Or.inl h
    · exact Or.inr h
  · right
    intro u hu v hv
    rcases (hmem_rest u hu v hv).2 with h | h | h | h
    · exfalso
      have hstep := ball_step_bound hd (hsymm u0 u hu) (hsymm v0 v hv) h0.1 (by omega) (hmem_rest u hu v hv).1
      omega
    · exfalso
      have hstep := ball_step_bound hd (hsymm u0 u hu) (hsymm v0 v hv) h0.1 (by omega) (hmem_rest u hu v hv).1
      omega
    · exact Or.inl h
    · exact Or.inr h

end OMA.S_arxiv_1810_08963

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08963.main := OMA.S_arxiv_1810_08963.w_main
