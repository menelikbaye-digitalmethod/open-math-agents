import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2

/-!
Reduction Erdos559.erdos_559.variants.draganic_petrova.R2.H2.R1
Splits R2.H2 into:
  H1: Bounded-degree partition-universal + edge-robust host graph for all tree-blowups `T[K_k]`
  H2: Sparse pseudorandom host graph `Γ` from any bounded-degree base graph (with edge count
      `≤ N^(3/2 + 2δ)`, upper/lower uniformity, robust `H_base`-embedding, GKRS two-sided
      regularity inheritance, and Draganić–Petrova cycle embedding in lower-regular slices)
Main theorem proves `H1 → H2 → R2.H2` via:
  - 3-color Ramsey theorem on almost-complete graphs,
  - Kohayakawa–Rödl 2-color Sparse Regularity Lemma,
  - simultaneous-shrink vertex trimming & GKRS inheritance assembly.
-/

namespace OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R1

open Finset Real Set SimpleGraph

def H1 : Prop :=
  open scoped Classical in
  ∀ (k : ℕ), 1 ≤ k →
    ∃ (d₀ c_H : ℝ) (Δ N_H : ℕ), 0 < d₀ ∧ d₀ ≤ 1 / 100 ∧ 0 < c_H ∧ 1 ≤ Δ ∧
      ∀ (N : ℕ), N_H ≤ N →
        ∃ (H : SimpleGraph (Fin N)),
          H.maxDegree ≤ Δ ∧ (N : ℝ) ≤ (H.edgeSet.ncard : ℝ) ∧
          ∀ (W : Finset (Fin N)), (99 / 100 : ℝ) * N ≤ W.card →
            (∀ (R : SimpleGraph (Fin N)), R ≤ H →
              (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c_H * N →
                T.IsTree → T.maxDegree ≤ k →
                ∃ ψ : Fin m × Fin k ↪ W,
                  ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → R.Adj (ψ x).1 (ψ y).1) ∨
              (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c_H * N →
                T.IsTree → T.maxDegree ≤ k →
                ∃ ψ : Fin m × Fin k ↪ W,
                  ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → (H \ R).Adj (ψ x).1 (ψ y).1)) ∧
            (∀ (F : SimpleGraph (Fin N)), F ≤ H →
              (1 - 4 * d₀) * (H.edgeSet.ncard : ℝ) ≤ (F.edgeSet.ncard : ℝ) →
              ∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c_H * N →
                T.IsTree → T.maxDegree ≤ k →
                ∃ ψ : Fin m × Fin k ↪ W,
                  ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F.Adj (ψ x).1 (ψ y).1)

def H2 : Prop :=
  open scoped Classical in
  ∀ δ ∈ Ioc 0 (1 / 100 : ℝ), ∀ ℓ : ℕ, 5 ≤ ℓ → 1 < δ * (4 * (ℓ : ℝ) - 6) →
  ∀ d₀ ∈ Ioc 0 (1 / 100 : ℝ),
  ∃ ε₂ ∈ Ioc 0 (1 / 100 : ℝ), ∃ ε₃ ∈ Ioc 0 (d₀ / 1000 : ℝ),
  ∀ αr ∈ Ioc 0 (1 : ℝ), ∀ Δ ≥ 1,
  ∃ Kb ≥ 1, ∃ K₀ > (0 : ℝ), ∃ c₀ ∈ Ioc 0 (1 / 10 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∀ Hb : SimpleGraph (Fin (N / Kb)), Hb.maxDegree ≤ Δ → ((N / Kb : ℕ) : ℝ) ≤ Hb.edgeSet.ncard →
  ∃ (Γ : SimpleGraph (Fin N)) (p : ℝ),
    let e {m} (G : SimpleGraph (Fin m)) (A B : Finset _) : ℝ := #((A ×ˢ B).filter fun x => G.Adj x.1 x.2)
    let d G A B : ℝ := e G A B / (#A * #B * p)
    let ε' : ℝ := 100 * ε₃ / d₀
    (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4 ≤ p ∧ p ≤ 1 ∧ (Γ.edgeSet.ncard : ℝ) ≤ (N : ℝ) ^ (3 / 2 + 2 * δ) ∧
    (∀ U W, K₀ / p ≤ #U → K₀ / p ≤ #W → d Γ U W ≤ 3 / 2) ∧
    (∀ U W, Disjoint U W → αr * N ≤ #U → αr * N ≤ #W → 3 / 4 ≤ d Γ U W) ∧
    (∀ W, αr * N ≤ #W → ∀ F ≤ Γ, (1 - 3 * d₀) * e Γ W W ≤ e F W W →
      ∃ φ : Fin (N / Kb) ↪ Fin N, Hb ≤ Γ.comap φ ∧ (99 / 100 : ℝ) * (N / Kb : ℕ) ≤ #(univ.filter (φ · ∈ W)) ∧
        (1 - 4 * d₀) * e Hb univ univ ≤ e (Hb ⊓ F.comap φ) univ univ) ∧
    (∀ F ≤ Γ,
      (∀ A B, Disjoint A B → αr * N ≤ #A → αr * N ≤ #B → d₀ / 4 ≤ d F A B →
        (∀ A' ⊆ A, ∀ B' ⊆ B, ε₂ * #A ≤ #A' → ε₂ * #B ≤ #B' → |d F A' B' - d F A B| ≤ ε₂) →
        ∃ Bad : Finset _, (#Bad : ℝ) ≤ d₀ * αr * N / 100000 ∧
          ∀ x ∉ Bad ∪ A ∪ B, ∀ y ∉ Bad ∪ A ∪ B,
          ∀ S₁ ⊆ A.filter (F.Adj x), ∀ S₂ ⊆ B.filter (F.Adj y),
            ε₃ * #A * p ≤ #S₁ → ε₃ * #B * p ≤ #S₂ → d₀ / 16 ≤ d F S₁ S₂) ∧
      (∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c₀ * N → ∀ (u : Fin L → Fin N) (S : Fin L → Finset _),
        (∀ x, #(univ.filter (u · = x)) ≤ 3) →
        (∀ r, Disjoint (S r) (S (r + 1)) ∧ (∀ v ∈ S r, F.Adj (u r) v) ∧ d₀ * αr * N * p / 100 ≤ #(S r)) →
        (∀ r, ∀ A ⊆ S r, ∀ B ⊆ S (r + 1), ε' * #(S r) ≤ #A → ε' * #(S (r + 1)) ≤ #B → d₀ / 16 ≤ d F A B) →
        ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F.Adj (f r) (f (r + 1))))

section Helpers

/- ### Section 1: 3-Color Ramsey Theorem (for 3-colored symmetric relations) -/

private lemma ramsey3_aux :
    ∀ (a b c : ℕ), ∃ R : ℕ, ∀ {α : Type*} [DecidableEq α] (S : Finset α), R ≤ #S →
      ∀ (col : α → α → Fin 3), (∀ x y, col x y = col y x) →
        (∃ T ⊆ S, #T = a ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = 0) ∨
        (∃ T ⊆ S, #T = b ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = 1) ∨
        (∃ T ⊆ S, #T = c ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = 2) := by
  intro a
  induction a with
  | zero =>
    intro b c
    exact ⟨0, fun S _ _ _ => Or.inl ⟨∅, empty_subset _, card_empty, by simp⟩⟩
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro c
      exact ⟨0, fun S _ _ _ => Or.inr (Or.inl ⟨∅, empty_subset _, card_empty, by simp⟩)⟩
    | succ b ihb =>
      intro c
      induction c with
      | zero =>
        exact ⟨0, fun S _ _ _ => Or.inr (Or.inr ⟨∅, empty_subset _, card_empty, by simp⟩)⟩
      | succ c ihc =>
        obtain ⟨R₁, hR₁⟩ := iha (b + 1) (c + 1)
        obtain ⟨R₂, hR₂⟩ := ihb (c + 1)
        obtain ⟨R₃, hR₃⟩ := ihc
        refine ⟨R₁ + R₂ + R₃ + 1, fun S hS col hsym => ?_⟩
        have hSne : S.Nonempty := card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hSne
        set S' := S.erase v
        have hS' : R₁ + R₂ + R₃ ≤ #S' := by
          rw [card_erase_of_mem hv]; omega
        set S₀ := S'.filter (fun x => col v x = 0)
        set S₁ := S'.filter (fun x => col v x = 1)
        set S₂ := S'.filter (fun x => col v x = 2)
        have hcov : S' ⊆ S₀ ∪ (S₁ ∪ S₂) := by
          intro x hx
          rw [Finset.mem_union, Finset.mem_union]
          simp only [Finset.mem_filter, S₀, S₁, S₂]
          have h3 := (col v x).isLt
          rcases (by omega : (col v x).val = 0 ∨ (col v x).val = 1 ∨ (col v x).val = 2) with h | h | h
          · left; exact ⟨hx, Fin.ext h⟩
          · right; left; exact ⟨hx, Fin.ext h⟩
          · right; right; exact ⟨hx, Fin.ext h⟩
        have hsum : #S' ≤ #S₀ + #S₁ + #S₂ := by
          calc #S' ≤ #(S₀ ∪ (S₁ ∪ S₂)) := Finset.card_le_card hcov
            _ ≤ #S₀ + #(S₁ ∪ S₂) := Finset.card_union_le _ _
            _ ≤ #S₀ + (#S₁ + #S₂) := Nat.add_le_add_left (Finset.card_union_le _ _) _
            _ = #S₀ + #S₁ + #S₂ := by omega
        by_cases h0 : R₁ ≤ #S₀
        · rcases hR₁ S₀ h0 col hsym with ⟨T, hTS₀, hTcard, hTcol⟩ | h | h
          · left
            refine ⟨insert v T, insert_subset hv (hTS₀.trans ((filter_subset _ _).trans (erase_subset _ _))), ?_, ?_⟩
            · have hvT : v ∉ T := fun hvT => (mem_erase.mp (mem_filter.mp (hTS₀ hvT)).1).1 rfl
              rw [card_insert_of_notMem hvT, hTcard]
            · intro x hx y hy hxy
              rcases mem_insert.mp hx with rfl | hxT <;> rcases mem_insert.mp hy with rfl | hyT
              · exact absurd rfl hxy
              · exact (mem_filter.mp (hTS₀ hyT)).2
              · rw [hsym]; exact (mem_filter.mp (hTS₀ hxT)).2
              · exact hTcol x hxT y hyT hxy
          · right; left
            obtain ⟨T, hT, hTc, hTcol⟩ := h
            exact ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), hTc, hTcol⟩
          · right; right
            obtain ⟨T, hT, hTc, hTcol⟩ := h
            exact ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), hTc, hTcol⟩
        · by_cases h1 : R₂ ≤ #S₁
          · rcases hR₂ S₁ h1 col hsym with h | ⟨T, hTS₁, hTcard, hTcol⟩ | h
            · left
              obtain ⟨T, hT, hTc, hTcol⟩ := h
              exact ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), hTc, hTcol⟩
            · right; left
              refine ⟨insert v T, insert_subset hv (hTS₁.trans ((filter_subset _ _).trans (erase_subset _ _))), ?_, ?_⟩
              · have hvT : v ∉ T := fun hvT => (mem_erase.mp (mem_filter.mp (hTS₁ hvT)).1).1 rfl
                rw [card_insert_of_notMem hvT, hTcard]
              · intro x hx y hy hxy
                rcases mem_insert.mp hx with rfl | hxT <;> rcases mem_insert.mp hy with rfl | hyT
                · exact absurd rfl hxy
                · exact (mem_filter.mp (hTS₁ hyT)).2
                · rw [hsym]; exact (mem_filter.mp (hTS₁ hxT)).2
                · exact hTcol x hxT y hyT hxy
            · right; right
              obtain ⟨T, hT, hTc, hTcol⟩ := h
              exact ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), hTc, hTcol⟩
          · have h2 : R₃ ≤ #S₂ := by omega
            rcases hR₃ S₂ h2 col hsym with h | h | ⟨T, hTS₂, hTcard, hTcol⟩
            · left
              obtain ⟨T, hT, hTc, hTcol⟩ := h
              exact ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), hTc, hTcol⟩
            · right; left
              obtain ⟨T, hT, hTc, hTcol⟩ := h
              exact ⟨T, hT.trans ((filter_subset _ _).trans (erase_subset _ _)), hTc, hTcol⟩
            · right; right
              refine ⟨insert v T, insert_subset hv (hTS₂.trans ((filter_subset _ _).trans (erase_subset _ _))), ?_, ?_⟩
              · have hvT : v ∉ T := fun hvT => (mem_erase.mp (mem_filter.mp (hTS₂ hvT)).1).1 rfl
                rw [card_insert_of_notMem hvT, hTcard]
              · intro x hx y hy hxy
                rcases mem_insert.mp hx with rfl | hxT <;> rcases mem_insert.mp hy with rfl | hyT
                · exact absurd rfl hxy
                · exact (mem_filter.mp (hTS₂ hyT)).2
                · rw [hsym]; exact (mem_filter.mp (hTS₂ hxT)).2
                · exact hTcol x hxT y hyT hxy

/-- Turán + 3-color Ramsey for almost-complete 3-colored graphs (used on the regularity reduced graph). -/
private lemma ramsey3_almost_complete (s : ℕ) :
    ∃ (R : ℕ) (η : ℝ), 1 ≤ R ∧ 0 < η ∧
      ∀ {α : Type*} [DecidableEq α] (S : Finset α), R ≤ #S →
        ∀ (good : α → α → Prop) [DecidableRel good],
          (∀ x y, good x y → good y x) →
          (#((S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ ¬ good e.1 e.2)) : ℝ) ≤ η * (#S : ℝ) ^ 2 →
          ∀ (col : α → α → Fin 3), (∀ x y, col x y = col y x) →
            ∃ (c : Fin 3) (T : Finset α), T ⊆ S ∧ #T = s ∧
              ∀ x ∈ T, ∀ y ∈ T, x ≠ y → good x y ∧ col x y = c := by
  obtain ⟨R₀, hR₀⟩ := ramsey3_aux s s s
  set R₁ := max 2 R₀
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by
    have : 0 < R₁ := lt_of_lt_of_le (by omega : 0 < 2) (le_max_left 2 R₀)
    exact_mod_cast this
  refine ⟨4 * R₁, 1 / (4 * (R₁ : ℝ) ^ 2), by omega, by positivity, ?_⟩
  intro α _ S hS good _ hgood_sym hbad col hcol_sym
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by
    have : 0 < #S := by omega
    exact_mod_cast this
  set badN : α → Finset α := fun v => S.filter (fun w => v ≠ w ∧ ¬ good v w)
  have hsum_bad : ∑ v ∈ S, (#(badN v) : ℝ) =
      (#((S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ ¬ good e.1 e.2)) : ℝ) := by
    have hnat : ∑ v ∈ S, #(badN v) = #((S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ ¬ good e.1 e.2)) := by
      calc ∑ v ∈ S, #(badN v)
          = ∑ v ∈ S, #((badN v).map ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
            refine Finset.sum_congr rfl fun v _ => (Finset.card_map _).symm
        _ = #(S.biUnion (fun v => (badN v).map ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩)) := by
            rw [Finset.card_biUnion]
            intro v₁ _ v₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro e he₁ he₂
            simp only [Finset.mem_map] at he₁ he₂
            obtain ⟨_, _, rfl⟩ := he₁
            obtain ⟨_, _, hEq⟩ := he₂
            exact hne (Prod.mk.inj hEq).1.symm
        _ = #((S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ ¬ good e.1 e.2)) := by
            congr 1
            ext ⟨v, w⟩
            simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_product, badN]
            constructor
            · rintro ⟨v', hv', w', ⟨hw', hne, hng⟩, hEq⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
              exact ⟨⟨hv', hw'⟩, hne, hng⟩
            · rintro ⟨⟨hv', hw'⟩, hne, hng⟩
              exact ⟨v, hv', w, ⟨hw', hne, hng⟩, rfl⟩
    exact_mod_cast hnat
  set Glow := S.filter (fun v => (#(badN v) : ℝ) < (#S : ℝ) / (2 * (R₁ : ℝ)))
  set Ghigh := S.filter (fun v => ¬ ((#(badN v) : ℝ) < (#S : ℝ) / (2 * (R₁ : ℝ))))
  have hGhigh_le : (#Ghigh : ℝ) ≤ (#S : ℝ) / (2 * (R₁ : ℝ)) := by
    have h1 : (#Ghigh : ℝ) * ((#S : ℝ) / (2 * (R₁ : ℝ))) ≤ ∑ v ∈ Ghigh, (#(badN v) : ℝ) := by
      calc (#Ghigh : ℝ) * ((#S : ℝ) / (2 * (R₁ : ℝ)))
          = ∑ _v ∈ Ghigh, ((#S : ℝ) / (2 * (R₁ : ℝ))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Ghigh, (#(badN v) : ℝ) := by
            apply sum_le_sum
            intro v hv
            have := (Finset.mem_filter.mp hv).2
            linarith
    have h2 : ∑ v ∈ Ghigh, (#(badN v) : ℝ) ≤ ∑ v ∈ S, (#(badN v) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have h3 : (#Ghigh : ℝ) * ((#S : ℝ) / (2 * (R₁ : ℝ))) ≤
        ((#S : ℝ) / (2 * (R₁ : ℝ))) * ((#S : ℝ) / (2 * (R₁ : ℝ))) := by
      have hsq : (1 / (4 * (R₁ : ℝ) ^ 2)) * (#S : ℝ) ^ 2 =
          ((#S : ℝ) / (2 * (R₁ : ℝ))) * ((#S : ℝ) / (2 * (R₁ : ℝ))) := by
        field_simp; ring
      linarith
    have hpos : (0 : ℝ) < (#S : ℝ) / (2 * (R₁ : ℝ)) := by positivity
    exact le_of_mul_le_mul_right h3 hpos
  have h_clique : ∀ k ≤ R₁, ∃ U ⊆ Glow, #U = k ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → good x y := by
    intro k hk
    induction k with
    | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
    | succ k ih =>
      obtain ⟨U, hUG, hUcard, hUgood⟩ := ih (by omega)
      set Forb := Ghigh ∪ U ∪ U.biUnion badN
      have hForb_card : (#Forb : ℝ) < (#S : ℝ) := by
        have h1 : #Forb ≤ #Ghigh + #U + #(U.biUnion badN) := by
          calc #Forb ≤ #(Ghigh ∪ U) + #(U.biUnion badN) := Finset.card_union_le _ _
            _ ≤ (#Ghigh + #U) + #(U.biUnion badN) := Nat.add_le_add_right (Finset.card_union_le _ _) _
        have h2 : #(U.biUnion badN) ≤ ∑ u ∈ U, #(badN u) := card_biUnion_le
        have h3 : (∑ u ∈ U, (#(badN u) : ℝ)) ≤ (k : ℝ) * ((#S : ℝ) / (2 * (R₁ : ℝ))) := by
          calc ∑ u ∈ U, (#(badN u) : ℝ)
              ≤ ∑ _u ∈ U, ((#S : ℝ) / (2 * (R₁ : ℝ))) := by
                apply sum_le_sum
                intro u hu
                exact le_of_lt (Finset.mem_filter.mp (hUG hu)).2
            _ = (#U : ℝ) * ((#S : ℝ) / (2 * (R₁ : ℝ))) := by rw [sum_const, nsmul_eq_mul]
            _ = (k : ℝ) * ((#S : ℝ) / (2 * (R₁ : ℝ))) := by rw [hUcard]
        have h4 : (#Forb : ℝ) ≤ (#Ghigh : ℝ) + (k : ℝ) + (k : ℝ) * ((#S : ℝ) / (2 * (R₁ : ℝ))) := by
          have h1r : (#Forb : ℝ) ≤ (#Ghigh : ℝ) + (#U : ℝ) + (#(U.biUnion badN) : ℝ) := by exact_mod_cast h1
          have h2r : (#(U.biUnion badN) : ℝ) ≤ ∑ u ∈ U, (#(badN u) : ℝ) := by exact_mod_cast h2
          rw [hUcard] at h1r
          linarith
        have hk_le : (k : ℝ) + 1 ≤ (R₁ : ℝ) := by exact_mod_cast hk
        have hS_ge : 4 * (R₁ : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS
        have h5 : (1 + (k : ℝ)) * ((#S : ℝ) / (2 * (R₁ : ℝ))) ≤ (#S : ℝ) / 2 := by
          have : (1 + (k : ℝ)) / (2 * (R₁ : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          calc (1 + (k : ℝ)) * ((#S : ℝ) / (2 * (R₁ : ℝ)))
              = ((1 + (k : ℝ)) / (2 * (R₁ : ℝ))) * (#S : ℝ) := by ring
            _ ≤ (1 / 2) * (#S : ℝ) := mul_le_mul_of_nonneg_right this hS_pos.le
            _ = (#S : ℝ) / 2 := by ring
        linarith
      have hS_not_sub : ¬ (S ⊆ Forb) := by
        intro hsub
        have : (#S : ℝ) ≤ (#Forb : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        linarith
      obtain ⟨v, hvS, hvForb⟩ := Finset.not_subset.mp hS_not_sub
      have hv_not_high : v ∉ Ghigh := fun h => hvForb (mem_union_left _ (mem_union_left _ h))
      have hv_not_U : v ∉ U := fun h => hvForb (mem_union_left _ (mem_union_right _ h))
      have hv_not_bad : v ∉ U.biUnion badN := fun h => hvForb (mem_union_right _ h)
      have hvGlow : v ∈ Glow := by
        simp only [Glow, mem_filter]
        refine ⟨hvS, ?_⟩
        by_contra hlt
        exact hv_not_high (mem_filter.mpr ⟨hvS, hlt⟩)
      refine ⟨insert v U, insert_subset hvGlow hUG, by rw [card_insert_of_notMem hv_not_U, hUcard], ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxU <;> rcases mem_insert.mp hy with rfl | hyU
      · exact absurd rfl hxy
      · apply hgood_sym
        by_contra hng
        exact hv_not_bad (mem_biUnion.mpr ⟨y, hyU, mem_filter.mpr ⟨hvS, hxy.symm, hng⟩⟩)
      · by_contra hng
        exact hv_not_bad (mem_biUnion.mpr ⟨x, hxU, mem_filter.mpr ⟨hvS, hxy, hng⟩⟩)
      · exact hUgood x hxU y hyU hxy
  obtain ⟨U, hUG, hUcard, hUgood⟩ := h_clique R₁ le_rfl
  have hUS : U ⊆ S := hUG.trans (filter_subset _ _)
  have hU_ge : R₀ ≤ #U := by omega
  rcases hR₀ U hU_ge col hcol_sym with ⟨T, hTU, hTcard, hTcol⟩ | ⟨T, hTU, hTcard, hTcol⟩ | ⟨T, hTU, hTcard, hTcol⟩
  · exact ⟨0, T, hTU.trans hUS, hTcard, fun x hx y hy hxy => ⟨hUgood x (hTU hx) y (hTU hy) hxy, hTcol x hx y hy hxy⟩⟩
  · exact ⟨1, T, hTU.trans hUS, hTcard, fun x hx y hy hxy => ⟨hUgood x (hTU hx) y (hTU hy) hxy, hTcol x hx y hy hxy⟩⟩
  · exact ⟨2, T, hTU.trans hUS, hTcard, fun x hx y hy hxy => ⟨hUgood x (hTU hx) y (hTU hy) hxy, hTcol x hx y hy hxy⟩⟩


section SparseReg

variable {α : Type*} [DecidableEq α]

private noncomputable def eCount (G : SimpleGraph α) (A B : Finset α) : ℝ :=
  open scoped Classical in #((A ×ˢ B).filter fun x => G.Adj x.1 x.2)

private noncomputable def sDens (G : SimpleGraph α) (p : ℝ) (A B : Finset α) : ℝ :=
  eCount G A B / (#A * #B * p)

omit [DecidableEq α] in
private lemma eCount_nonneg (G : SimpleGraph α) (A B : Finset α) : 0 ≤ eCount G A B := by
  unfold eCount; positivity

omit [DecidableEq α] in
private lemma sDens_nonneg (G : SimpleGraph α) {p : ℝ} (hp : 0 ≤ p) (A B : Finset α) :
    0 ≤ sDens G p A B := by
  unfold sDens
  exact div_nonneg (eCount_nonneg G A B) (by positivity)

omit [DecidableEq α] in
private lemma eCount_mono (G : SimpleGraph α) {A' A B' B : Finset α}
    (hA : A' ⊆ A) (hB : B' ⊆ B) : eCount G A' B' ≤ eCount G A B := by
  classical
  unfold eCount
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hA hB))

omit [DecidableEq α] in
private lemma eCount_comm (G : SimpleGraph α) (A B : Finset α) : eCount G A B = eCount G B A := by
  classical
  unfold eCount
  have h : #((A ×ˢ B).filter fun x => G.Adj x.1 x.2) = #((B ×ˢ A).filter fun x => G.Adj x.1 x.2) := by
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.symm⟩
    · intro x₁ _ x₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_product] at hy
      exact ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy.1.2, hy.1.1⟩, hy.2.symm⟩, rfl⟩
  exact_mod_cast h

omit [DecidableEq α] in
private lemma sDens_comm (G : SimpleGraph α) (p : ℝ) (A B : Finset α) :
    sDens G p A B = sDens G p B A := by
  unfold sDens
  rw [eCount_comm, mul_comm (#A : ℝ) (#B : ℝ)]

private lemma eCount_biUnion_left {ι : Type*} (G : SimpleGraph α) (I : Finset ι) (f : ι → Finset α)
    (hdisj : (I : Set ι).PairwiseDisjoint f) (B : Finset α) :
    eCount G (I.biUnion f) B = ∑ i ∈ I, eCount G (f i) B := by
  classical
  unfold eCount
  have hnat : #(((I.biUnion f) ×ˢ B).filter fun x => G.Adj x.1 x.2) =
      ∑ i ∈ I, #((f i ×ˢ B).filter fun x => G.Adj x.1 x.2) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨⟨i, hi, hu⟩, hv⟩, hadj⟩
        exact ⟨i, hi, ⟨hu, hv⟩, hadj⟩
      · rintro ⟨i, hi, ⟨hu, hv⟩, hadj⟩
        exact ⟨⟨⟨i, hi, hu⟩, hv⟩, hadj⟩
    · intro i₁ hi₁ i₂ hi₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_product] at hx₁ hx₂
      exact Finset.disjoint_left.mp (hdisj hi₁ hi₂ hne) hx₁.1.1 hx₂.1.1
  exact_mod_cast hnat

private lemma eCount_biUnion_right {ι : Type*} (G : SimpleGraph α) (A : Finset α)
    (J : Finset ι) (g : ι → Finset α) (hdisj : (J : Set ι).PairwiseDisjoint g) :
    eCount G A (J.biUnion g) = ∑ j ∈ J, eCount G A (g j) := by
  rw [eCount_comm, eCount_biUnion_left G J g hdisj A]
  exact Finset.sum_congr rfl fun j _ => eCount_comm G (g j) A

private lemma eCount_sdiff_add_left (G : SimpleGraph α) {A' A : Finset α} (hA : A' ⊆ A)
    (B : Finset α) : eCount G (A \ A') B + eCount G A' B = eCount G A B := by
  classical
  have hdisj : Disjoint (A \ A') A' := disjoint_sdiff_self_left
  have hunion : (A \ A') ∪ A' = A := sdiff_union_of_subset hA
  have hnat : #(((A \ A') ×ˢ B).filter fun x => G.Adj x.1 x.2) +
      #((A' ×ˢ B).filter fun x => G.Adj x.1 x.2) =
      #((A ×ˢ B).filter fun x => G.Adj x.1 x.2) := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨⟨hu, _⟩, hv⟩, hadj⟩ | ⟨⟨hu, hv⟩, hadj⟩)
        · exact ⟨⟨hu, hv⟩, hadj⟩
        · exact ⟨⟨hA hu, hv⟩, hadj⟩
      · rintro ⟨⟨hu, hv⟩, hadj⟩
        by_cases h : u ∈ A'
        · exact Or.inr ⟨⟨h, hv⟩, hadj⟩
        · exact Or.inl ⟨⟨⟨hu, h⟩, hv⟩, hadj⟩
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hx₁ hx₂
      exact hx₁.1.1.2 hx₂.1.1
  unfold eCount
  exact_mod_cast hnat

private lemma eCount_sdiff_add_right (G : SimpleGraph α) (A : Finset α) {B' B : Finset α}
    (hB : B' ⊆ B) : eCount G A (B \ B') + eCount G A B' = eCount G A B := by
  rw [eCount_comm G A (B \ B'), eCount_comm G A B', eCount_comm G A B]
  exact eCount_sdiff_add_left G hB A

/-- Weighted Cauchy-Schwarz with deviation lower bound on a subset `J ⊆ I`. -/
private lemma weighted_sq_sub_mean_sq {ι : Type*} (I J : Finset ι) (hJI : J ⊆ I)
    (w x : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (hWI : 0 < ∑ i ∈ I, w i) (hWJ : 0 < ∑ i ∈ J, w i) :
    (∑ i ∈ J, w i) * ((∑ i ∈ J, w i * x i) / (∑ i ∈ J, w i) -
      (∑ i ∈ I, w i * x i) / (∑ i ∈ I, w i)) ^ 2 ≤
    (∑ i ∈ I, w i * (x i) ^ 2) - (∑ i ∈ I, w i * x i) ^ 2 / (∑ i ∈ I, w i) := by
  set WI := ∑ i ∈ I, w i
  set WJ := ∑ i ∈ J, w i
  set μ := (∑ i ∈ I, w i * x i) / WI
  set μJ := (∑ i ∈ J, w i * x i) / WJ
  have hvar : ∑ i ∈ I, w i * (x i - μ) ^ 2 =
      (∑ i ∈ I, w i * (x i) ^ 2) - (∑ i ∈ I, w i * x i) ^ 2 / WI := by
    have hexp : ∑ i ∈ I, w i * (x i - μ) ^ 2 =
        (∑ i ∈ I, w i * (x i) ^ 2) - 2 * μ * (∑ i ∈ I, w i * x i) + μ ^ 2 * WI := by
      calc ∑ i ∈ I, w i * (x i - μ) ^ 2
          = ∑ i ∈ I, (w i * (x i) ^ 2 - 2 * μ * (w i * x i) + μ ^ 2 * w i) := by
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i ∈ I, w i * (x i) ^ 2) - ∑ i ∈ I, 2 * μ * (w i * x i) + ∑ i ∈ I, μ ^ 2 * w i := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i ∈ I, w i * (x i) ^ 2) - 2 * μ * (∑ i ∈ I, w i * x i) + μ ^ 2 * WI := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp]
    dsimp only [μ]
    field_simp [hWI.ne']
    ring
  rw [← hvar]
  have hsub : ∑ i ∈ J, w i * (x i - μ) ^ 2 ≤ ∑ i ∈ I, w i * (x i - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hJI fun i hi _ => mul_nonneg (hw i hi) (sq_nonneg _)
  have hJcs : WJ * (μJ - μ) ^ 2 ≤ ∑ i ∈ J, w i * (x i - μ) ^ 2 := by
    have hdiff : ∑ i ∈ J, w i * ((x i - μ) - (μJ - μ)) ^ 2 =
        (∑ i ∈ J, w i * (x i - μ) ^ 2) - WJ * (μJ - μ) ^ 2 := by
      have h1 : ∑ i ∈ J, w i * (x i - μ) = WJ * (μJ - μ) := by
        calc ∑ i ∈ J, w i * (x i - μ)
            = (∑ i ∈ J, w i * x i) - μ * WJ := by
              rw [show (∑ i ∈ J, w i * (x i - μ)) = ∑ i ∈ J, (w i * x i - μ * w i) from
                Finset.sum_congr rfl fun i _ => by ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = WJ * (μJ - μ) := by dsimp only [μJ]; field_simp [hWJ.ne']
      calc ∑ i ∈ J, w i * ((x i - μ) - (μJ - μ)) ^ 2
          = ∑ i ∈ J, (w i * (x i - μ) ^ 2 - 2 * (μJ - μ) * (w i * (x i - μ)) + (μJ - μ) ^ 2 * w i) := by
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i ∈ J, w i * (x i - μ) ^ 2) - 2 * (μJ - μ) * (∑ i ∈ J, w i * (x i - μ)) +
            (μJ - μ) ^ 2 * WJ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (∑ i ∈ J, w i * (x i - μ) ^ 2) - WJ * (μJ - μ) ^ 2 := by rw [h1]; ring
    have hnn : 0 ≤ ∑ i ∈ J, w i * ((x i - μ) - (μJ - μ)) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i (hJI hi)) (sq_nonneg _)
    linarith
  exact hJcs.trans hsub

private lemma mean_sq_ge_sq_mean {ι : Type*} (I : Finset ι) (x : ι → ℝ) (hI : 0 < #I) :
    ((∑ i ∈ I, x i) / (#I : ℝ)) ^ 2 ≤ (∑ i ∈ I, (x i) ^ 2) / (#I : ℝ) := by
  have hIpos : (0 : ℝ) < (#I : ℝ) := by exact_mod_cast hI
  have h := weighted_sq_sub_mean_sq I I Finset.Subset.rfl (fun _ => 1) x (fun _ _ => zero_le_one)
    (by simp [hIpos]) (by simp [hIpos])
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, sub_self] at h
  have h1 : (∑ i ∈ I, x i) ^ 2 / (#I : ℝ) ≤ ∑ i ∈ I, (x i) ^ 2 := by
    have : (0 : ℝ) ^ 2 = 0 := by norm_num
    nlinarith
  have h2 : ((∑ i ∈ I, x i) / (#I : ℝ)) ^ 2 = ((∑ i ∈ I, x i) ^ 2 / (#I : ℝ)) / (#I : ℝ) := by
    field_simp [hIpos.ne']
  rw [h2]
  exact div_le_div_of_nonneg_right h1 hIpos.le

/-- Partition a Finset `S` into `#S / s'` pairwise disjoint subsets of exact cardinality `s'`. -/
private lemma chunk_finset (S : Finset α) (s' : ℕ) (hs' : 0 < s') :
    ∃ C : Finset (Finset α),
      (∀ c ∈ C, c ⊆ S ∧ #c = s') ∧
      (C : Set (Finset α)).PairwiseDisjoint id ∧
      #C = #S / s' := by
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hlt : n < s'
    · refine ⟨∅, by simp, by simp, ?_⟩
      exact (Nat.div_eq_of_lt hlt).symm
    · have hle : s' ≤ #S := by omega
      obtain ⟨c, hcS, hccard⟩ := Finset.exists_subset_card_eq hle
      have hsub_card : #(S \ c) = n - s' := by
        rw [Finset.card_sdiff_of_subset hcS, hn, hccard]
      obtain ⟨C', hC'sub, hC'disj, hC'card⟩ := ih (n - s') (by omega) (S \ c) hsub_card
      have hc_not_mem : c ∉ C' := by
        intro hcC'
        have hdisj : Disjoint c (S \ c) := disjoint_sdiff
        have hsub : c ⊆ S \ c := (hC'sub c hcC').1
        have hemp : c = ∅ := disjoint_self.mp (hdisj.mono_right hsub)
        rw [hemp, Finset.card_empty] at hccard
        omega
      refine ⟨insert c C', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxC'
        · exact ⟨hcS, hccard⟩
        · exact ⟨(hC'sub x hxC').1.trans sdiff_subset, (hC'sub x hxC').2⟩
      · intro x hx y hy hxy
        change Disjoint x y
        rcases Finset.mem_insert.mp hx with rfl | hxC' <;> rcases Finset.mem_insert.mp hy with rfl | hyC'
        · exact absurd rfl hxy
        · exact disjoint_sdiff.mono_right (hC'sub y hyC').1
        · exact disjoint_sdiff.symm.mono_left (hC'sub x hxC').1
        · exact hC'disj hxC' hyC' hxy
      · rw [Finset.card_insert_of_notMem hc_not_mem, hC'card]
        have hle_n : s' ≤ n := by omega
        have : n = (n - s') + s' := (Nat.sub_add_cancel hle_n).symm
        conv_rhs => rw [this, Nat.add_div_right _ hs']

/-- Refine a set `A` with respect to a family `F` (`#F ≤ k`) into `q'` pairwise disjoint chunks of
    exact cardinality `s'`, each either contained in or disjoint from every `X ∈ F`. -/
private lemma atom_chunk_finset (A : Finset α) (F : Finset (Finset α)) (k s' q' : ℕ)
    (hFk : #F ≤ k) (hs' : 0 < s') (hq' : q' * s' + 2 ^ k * s' ≤ #A) :
    ∃ C : Finset (Finset α),
      #C = q' ∧
      (∀ c ∈ C, c ⊆ A ∧ #c = s') ∧
      (C : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ c ∈ C, ∀ X ∈ F, c ⊆ X ∨ Disjoint c X) := by
  classical
  let atom : (F → Bool) → Finset α := fun m =>
    A.filter (fun v => ∀ X : F, decide (v ∈ X.1) = m X)
  have hatom_disj : ((Finset.univ : Finset (F → Bool)) : Set (F → Bool)).PairwiseDisjoint atom := by
    intro m₁ _ m₂ _ hne
    change Disjoint (atom m₁) (atom m₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    apply hne
    funext X
    rw [← h1 X, h2 X]
  have hatom_union : (Finset.univ : Finset (F → Bool)).biUnion atom = A := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, atom, Finset.mem_filter]
    constructor
    · rintro ⟨_, hvA, _⟩; exact hvA
    · intro hvA
      exact ⟨fun X => decide (v ∈ X.1), hvA, fun _ => rfl⟩
  have hatom_sum : ∑ m : F → Bool, #(atom m) = #A := by
    rw [← Finset.card_biUnion hatom_disj, hatom_union]
  have hchunk : ∀ m : F → Bool, ∃ Cm : Finset (Finset α),
      (∀ c ∈ Cm, c ⊆ atom m ∧ #c = s') ∧ (Cm : Set (Finset α)).PairwiseDisjoint id ∧
      #Cm = #(atom m) / s' := fun m => chunk_finset (atom m) s' hs'
  choose Cm hCm_sub hCm_disj hCm_card using hchunk
  have hCm_pdisj : ((Finset.univ : Finset (F → Bool)) : Set (F → Bool)).PairwiseDisjoint Cm := by
    intro m₁ _ m₂ _ hne
    change Disjoint (Cm m₁) (Cm m₂)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have h1 := (hCm_sub m₁ c hc₁).1
    have h2 := (hCm_sub m₂ c hc₂).1
    have hcard := (hCm_sub m₁ c hc₁).2
    have hne_c : c.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne_c
    exact Finset.disjoint_left.mp (hatom_disj (Finset.mem_univ m₁) (Finset.mem_univ m₂) hne)
      (h1 hv) (h2 hv)
  set Call := (Finset.univ : Finset (F → Bool)).biUnion Cm
  have hCall_card_ge : q' ≤ #Call := by
    rw [Finset.card_biUnion hCm_pdisj]
    have hmul : #A ≤ (∑ m : F → Bool, #((Cm m))) * s' + 2 ^ k * s' := by
      rw [← hatom_sum, Finset.sum_mul]
      have h1 : ∀ m : F → Bool, #(atom m) ≤ #(Cm m) * s' + s' := by
        intro m
        rw [hCm_card m]
        have := Nat.div_add_mod (#(atom m)) s'
        have hmod := Nat.mod_lt (#(atom m)) hs'
        linarith
      have h2 : ∑ m : F → Bool, #(atom m) ≤ ∑ m : F → Bool, (#(Cm m) * s' + s') :=
        Finset.sum_le_sum fun m _ => h1 m
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, smul_eq_mul] at h2
      have hpow : 2 ^ #F ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hFk
      nlinarith
    nlinarith
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hCall_card_ge
  refine ⟨C, hCcard, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨m, _, hcm⟩ := Finset.mem_biUnion.mp (hCsub hc)
    exact ⟨(hCm_sub m c hcm).1.trans (Finset.filter_subset _ _), (hCm_sub m c hcm).2⟩
  · intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint c₁ c₂
    obtain ⟨m₁, _, hcm₁⟩ := Finset.mem_biUnion.mp (hCsub hc₁)
    obtain ⟨m₂, _, hcm₂⟩ := Finset.mem_biUnion.mp (hCsub hc₂)
    by_cases hm : m₁ = m₂
    · subst hm; exact hCm_disj m₁ hcm₁ hcm₂ hne
    · exact (hatom_disj (Finset.mem_univ m₁) (Finset.mem_univ m₂) hm).mono
        (hCm_sub m₁ c₁ hcm₁).1 (hCm_sub m₂ c₂ hcm₂).1
  · intro c hc X hX
    obtain ⟨m, _, hcm⟩ := Finset.mem_biUnion.mp (hCsub hc)
    cases hval : m ⟨X, hX⟩
    · right
      rw [Finset.disjoint_left]
      intro v hvc hvX
      have hv_atom := (Finset.mem_filter.mp ((hCm_sub m c hcm).1 hvc)).2 ⟨X, hX⟩
      simp [hvX, hval] at hv_atom
    · left
      intro v hvc
      have hv_atom := (Finset.mem_filter.mp ((hCm_sub m c hcm).1 hvc)).2 ⟨X, hX⟩
      simp [hval] at hv_atom
      exact hv_atom

lemma eCount_le_of_pad (G : SimpleGraph α) {p D hmin : ℝ} (hp : 0 < p)
    (hup : ∀ U W : Finset α, hmin ≤ #U → hmin ≤ #W → sDens G p U W ≤ D)
    {E A B : Finset α} (hEA : E ⊆ A) {u : ℕ} (hEu : #E ≤ u) (huA : u ≤ #A)
    (hu_min : hmin ≤ u) (hB_min : hmin ≤ #B) :
    eCount G E B ≤ D * u * #B * p := by
  by_cases hu0 : u = 0
  · subst hu0
    have hE0 : #E = 0 := by omega
    have hEemp : E = ∅ := Finset.card_eq_zero.mp hE0
    subst hEemp; unfold eCount; simp
  · have hdiff : u - #E ≤ #(A \ E) := by
      rw [Finset.card_sdiff_of_subset hEA]; omega
    obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hdiff
    set U := E ∪ F
    have hdisj : Disjoint E F := disjoint_sdiff.mono_right hFsub
    have hUcard : #U = u := by
      rw [Finset.card_union_of_disjoint hdisj, hFcard]; omega
    have hEU : E ⊆ U := Finset.subset_union_left
    have hd : sDens G p U B ≤ D := hup U B (by rw [hUcard]; exact hu_min) hB_min
    unfold sDens at hd
    by_cases hB0 : #B = 0
    · have hBemp : B = ∅ := Finset.card_eq_zero.mp hB0
      subst hBemp; unfold eCount; simp
    · have hUpos : (0 : ℝ) < (#U : ℝ) := by rw [hUcard]; positivity
      have hBpos : (0 : ℝ) < (#B : ℝ) := by positivity
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < #U * #B * p)).mp hd
      calc eCount G E B ≤ eCount G U B := eCount_mono G hEU Finset.Subset.rfl
        _ ≤ D * (#U * #B * p) := hmul
        _ = D * u * #B * p := by rw [hUcard]; ring

/-- Perturbation bound on `sDens` when removing at most an `η`-fraction from both sides. -/
lemma sDens_perturb (G : SimpleGraph α) {p D hmin η : ℝ}
    (hp : 0 < p) (hD : 0 ≤ D) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hup : ∀ U W : Finset α, hmin ≤ #U → hmin ≤ #W → sDens G p U W ≤ D)
    {A' A B' B : Finset α} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hA_rem : (#(A \ A') : ℝ) ≤ η * #A) (hB_rem : (#(B \ B') : ℝ) ≤ η * #B)
    (hA_big : 1 / η ≤ #A) (hB_big : 1 / η ≤ #B)
    (hA_min : hmin ≤ η * #A) (hB_min : hmin ≤ η * #B) :
    |sDens G p A' B' - sDens G p A B| ≤ 4 * D * η := by
  have hApos : (0 : ℝ) < #A := lt_of_lt_of_le (by positivity) hA_big
  have hBpos : (0 : ℝ) < #B := lt_of_lt_of_le (by positivity) hB_big
  have hηA_ge1 : 1 ≤ η * #A := by
    have := mul_le_mul_of_nonneg_left hA_big hη0.le
    rwa [mul_div_cancel₀ _ hη0.ne'] at this
  have hηB_ge1 : 1 ≤ η * #B := by
    have := mul_le_mul_of_nonneg_left hB_big hη0.le
    rwa [mul_div_cancel₀ _ hη0.ne'] at this
  set uA := Nat.ceil (η * #A)
  set uB := Nat.ceil (η * #B)
  have huA_ge : η * #A ≤ uA := Nat.le_ceil _
  have huB_ge : η * #B ≤ uB := Nat.le_ceil _
  have huA_le : (uA : ℝ) ≤ 2 * η * #A := by
    have hlt : (uA : ℝ) < η * #A + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have huB_le : (uB : ℝ) ≤ 2 * η * #B := by
    have hlt : (uB : ℝ) < η * #B + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have huA_le_A : uA ≤ #A := by
    have : (uA : ℝ) ≤ #A := by nlinarith
    exact_mod_cast this
  have huB_le_B : uB ≤ #B := by
    have : (uB : ℝ) ≤ #B := by nlinarith
    exact_mod_cast this
  have hE1 : #(A \ A') ≤ uA := by
    have : (#(A \ A') : ℝ) ≤ uA := hA_rem.trans huA_ge
    exact_mod_cast this
  have hE2 : #(B \ B') ≤ uB := by
    have : (#(B \ B') : ℝ) ≤ uB := hB_rem.trans huB_ge
    exact_mod_cast this
  have hA_min' : hmin ≤ #A := hA_min.trans (by nlinarith)
  have hB_min' : hmin ≤ #B := hB_min.trans (by nlinarith)
  have hdrop1 : eCount G (A \ A') B ≤ 2 * D * η * #A * #B * p := by
    have h := eCount_le_of_pad G hp hup sdiff_subset hE1 huA_le_A (hA_min.trans huA_ge) hB_min'
    calc eCount G (A \ A') B ≤ D * uA * #B * p := h
      _ ≤ D * (2 * η * #A) * #B * p := by gcongr
      _ = 2 * D * η * #A * #B * p := by ring
  have hdrop2 : eCount G A (B \ B') ≤ 2 * D * η * #A * #B * p := by
    rw [eCount_comm]
    have h := eCount_le_of_pad G hp hup sdiff_subset hE2 huB_le_B (hB_min.trans huB_ge) hA_min'
    calc eCount G (B \ B') A ≤ D * uB * #A * p := h
      _ ≤ D * (2 * η * #B) * #A * p := by gcongr
      _ = 2 * D * η * #A * #B * p := by ring
  have he_diff : eCount G A B - eCount G A' B' ≤ 4 * D * η * #A * #B * p := by
    have h1 := eCount_sdiff_add_left G hA B
    have h2 := eCount_sdiff_add_right G A' hB
    have h3 : eCount G A' (B \ B') ≤ eCount G A (B \ B') := eCount_mono G hA Finset.Subset.rfl
    linarith
  have he_le : eCount G A' B' ≤ eCount G A B := eCount_mono G hA hB
  have hA'_ge : (1 - η) * #A ≤ #A' := by
    have h := Finset.card_sdiff_add_card_eq_card hA
    have hr : (#(A \ A') : ℝ) + (#A' : ℝ) = (#A : ℝ) := by exact_mod_cast h
    linarith
  have hB'_ge : (1 - η) * #B ≤ #B' := by
    have h := Finset.card_sdiff_add_card_eq_card hB
    have hr : (#(B \ B') : ℝ) + (#B' : ℝ) = (#B : ℝ) := by exact_mod_cast h
    linarith
  have hA'_le : (#A' : ℝ) ≤ #A := by exact_mod_cast Finset.card_le_card hA
  have hB'_le : (#B' : ℝ) ≤ #B := by exact_mod_cast Finset.card_le_card hB
  have hA'pos : (0 : ℝ) < #A' := by
    have : 0 < (1 - η) * #A := mul_pos (by linarith) hApos
    linarith
  have hB'pos : (0 : ℝ) < #B' := by
    have : 0 < (1 - η) * #B := mul_pos (by linarith) hBpos
    linarith
  have hdAB_le : sDens G p A B ≤ D := hup A B hA_min' hB_min'
  have hdAB_nn : 0 ≤ sDens G p A B := sDens_nonneg G hp.le A B
  rw [abs_le]
  constructor
  · have h1 : eCount G A' B' / (#A * #B * p) ≤ sDens G p A' B' := by
      unfold sDens
      exact div_le_div_of_nonneg_left (eCount_nonneg G A' B') (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul hA'_le hB'_le hB'pos.le hApos.le) hp.le)
    have h2 : sDens G p A B - 4 * D * η ≤ eCount G A' B' / (#A * #B * p) := by
      unfold sDens
      have hpos : (0 : ℝ) < #A * #B * p := by positivity
      rw [sub_le_iff_le_add, ← mul_div_cancel_right₀ (4 * D * η) hpos.ne', ← add_div,
        div_le_div_iff_of_pos_right hpos]
      have : 4 * D * η * (#A * #B * p) = 4 * D * η * #A * #B * p := by ring
      linarith
    linarith
  · have hprod : (1 - 2 * η) * (#A * #B * p) ≤ #A' * #B' * p := by
      have h1 : (1 - 2 * η) * (#A * #B) ≤ (1 - η) * #A * ((1 - η) * #B) := by
        have : (1 - η) * #A * ((1 - η) * #B) - (1 - 2 * η) * (#A * #B) = η ^ 2 * (#A * #B) := by ring
        have hnn : 0 ≤ η ^ 2 * (#A * #B) := mul_nonneg (sq_nonneg η) (mul_nonneg hApos.le hBpos.le)
        linarith
      have h2 : (1 - η) * #A * ((1 - η) * #B) ≤ #A' * #B' :=
        mul_le_mul hA'_ge hB'_ge (mul_nonneg (by linarith) hBpos.le) hA'pos.le
      calc (1 - 2 * η) * (#A * #B * p) = (1 - 2 * η) * (#A * #B) * p := by ring
        _ ≤ (#A' * #B') * p := mul_le_mul_of_nonneg_right (h1.trans h2) hp.le
    have h12pos : (0 : ℝ) < 1 - 2 * η := by linarith
    have h1 : sDens G p A' B' ≤ sDens G p A B / (1 - 2 * η) := by
      unfold sDens
      have hden : (1 - 2 * η) * (#A * #B * p) > 0 := by positivity
      calc eCount G A' B' / (#A' * #B' * p)
          ≤ eCount G A B / (#A' * #B' * p) := div_le_div_of_nonneg_right he_le (by positivity)
        _ ≤ eCount G A B / ((1 - 2 * η) * (#A * #B * p)) :=
            div_le_div_of_nonneg_left (eCount_nonneg G A B) hden hprod
        _ = (eCount G A B / (#A * #B * p)) / (1 - 2 * η) := by rw [div_div, mul_comm (1 - 2 * η)]
    have h2 : sDens G p A B / (1 - 2 * η) - sDens G p A B ≤ 4 * D * η := by
      have heq : sDens G p A B / (1 - 2 * η) - sDens G p A B = (2 * η * sDens G p A B) / (1 - 2 * η) := by
        field_simp [h12pos.ne']; ring
      rw [heq, div_le_iff₀ h12pos]
      have h12ge : (1 / 2 : ℝ) ≤ 1 - 2 * η := by linarith
      calc 2 * η * sDens G p A B ≤ 2 * η * D := mul_le_mul_of_nonneg_left hdAB_le (by positivity)
        _ = 4 * D * η * (1 / 2) := by ring
        _ ≤ 4 * D * η * (1 - 2 * η) := mul_le_mul_of_nonneg_left h12ge (by positivity)
    linarith

private lemma pair_energy_avg (G : SimpleGraph α) {p : ℝ} (hp : 0 < p)
    {CA CB : Finset (Finset α)} {q' s' : ℕ} (hq' : 0 < q') (hs' : 0 < s')
    (hCA_card : #CA = q') (hCB_card : #CB = q')
    (hCA_sz : ∀ a ∈ CA, #a = s') (hCB_sz : ∀ b ∈ CB, #b = s')
    (hCA_disj : (CA : Set (Finset α)).PairwiseDisjoint id)
    (hCB_disj : (CB : Set (Finset α)).PairwiseDisjoint id) :
    (∑ a ∈ CA, ∑ b ∈ CB, sDens G p a b) / ((q' : ℝ) ^ 2) =
      sDens G p (CA.biUnion id) (CB.biUnion id) := by
  have hAcard : #(CA.biUnion id) = q' * s' := by
    rw [Finset.card_biUnion hCA_disj]
    calc ∑ a ∈ CA, #a = ∑ _a ∈ CA, s' := Finset.sum_congr rfl fun a ha => hCA_sz a ha
      _ = q' * s' := by rw [Finset.sum_const, smul_eq_mul, hCA_card]
  have hBcard : #(CB.biUnion id) = q' * s' := by
    rw [Finset.card_biUnion hCB_disj]
    calc ∑ b ∈ CB, #b = ∑ _b ∈ CB, s' := Finset.sum_congr rfl fun b hb => hCB_sz b hb
      _ = q' * s' := by rw [Finset.sum_const, smul_eq_mul, hCB_card]
  have hsum_e : ∑ a ∈ CA, ∑ b ∈ CB, eCount G a b = eCount G (CA.biUnion id) (CB.biUnion id) := by
    rw [eCount_biUnion_left G CA id hCA_disj]
    exact Finset.sum_congr rfl fun a _ => (eCount_biUnion_right G a CB id hCB_disj).symm
  have hsum_d : ∑ a ∈ CA, ∑ b ∈ CB, sDens G p a b =
      (∑ a ∈ CA, ∑ b ∈ CB, eCount G a b) / ((s' : ℝ) * (s' : ℝ) * p) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb => ?_
    unfold sDens
    rw [hCA_sz a ha, hCB_sz b hb]
  rw [hsum_d, hsum_e]
  unfold sDens
  rw [hAcard, hBcard]
  push_cast
  have hqpos : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hspos : (0 : ℝ) < s' := by exact_mod_cast hs'
  field_simp [hqpos.ne', hspos.ne', hp.ne']

private lemma sq_sub_ge_of_abs_le {x y D η : ℝ} (hy0 : 0 ≤ y) (hyD : y ≤ D)
    (hD : 0 ≤ D) (hη : 0 ≤ η) (hab : |x - y| ≤ 4 * D * η) :
    y ^ 2 - 8 * D ^ 2 * η ≤ x ^ 2 := by
  have hlow : y - 4 * D * η ≤ x := by linarith [(abs_le.mp hab).1]
  by_cases hxy : y ≤ x
  · have hsq : y ^ 2 ≤ x ^ 2 := by nlinarith
    have hnn : 0 ≤ 8 * D ^ 2 * η := by positivity
    linarith
  · have hlt : x < y := not_le.mp hxy
    have hsum : x + y ≤ 2 * D := by linarith
    have h1 : (y - x) * (y + x) ≤ (4 * D * η) * (2 * D) := by
      have hdiff : y - x ≤ 4 * D * η := by linarith
      have hdiff_nn : 0 ≤ y - x := by linarith
      by_cases hxp : 0 ≤ y + x
      · exact mul_le_mul hdiff (by linarith) hxp (by positivity)
      · have : (y - x) * (y + x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdiff_nn (by linarith)
        have : 0 ≤ (4 * D * η) * (2 * D) := by positivity
        linarith
    have h2 : y ^ 2 - x ^ 2 = (y - x) * (y + x) := by ring
    have h3 : (4 * D * η) * (2 * D) = 8 * D ^ 2 * η := by ring
    linarith

private lemma pair_energy_no_loss (G : SimpleGraph α) {p D hmin η : ℝ}
    (hp : 0 < p) (hD : 0 ≤ D) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hup : ∀ U W : Finset α, hmin ≤ #U → hmin ≤ #W → sDens G p U W ≤ D)
    {A B : Finset α} {CA CB : Finset (Finset α)} {s q' s' : ℕ}
    (hq' : 0 < q') (hs' : 0 < s')
    (hAs : #A = s) (hBs : #B = s)
    (hs_big : 1 / η ≤ s) (hs_min : hmin ≤ η * s)
    (hCA_card : #CA = q') (hCB_card : #CB = q')
    (hCA_sub : ∀ a ∈ CA, a ⊆ A ∧ #a = s') (hCB_sub : ∀ b ∈ CB, b ⊆ B ∧ #b = s')
    (hCA_disj : (CA : Set (Finset α)).PairwiseDisjoint id)
    (hCB_disj : (CB : Set (Finset α)).PairwiseDisjoint id)
    (hrem : (s : ℝ) - (q' : ℝ) * (s' : ℝ) ≤ η * s) :
    (sDens G p A B) ^ 2 - 8 * D ^ 2 * η ≤
      (∑ a ∈ CA, ∑ b ∈ CB, (sDens G p a b) ^ 2) / ((q' : ℝ) ^ 2) := by
  set A' := CA.biUnion id
  set B' := CB.biUnion id
  have hA'sub : A' ⊆ A := Finset.biUnion_subset.mpr fun a ha => (hCA_sub a ha).1
  have hB'sub : B' ⊆ B := Finset.biUnion_subset.mpr fun b hb => (hCB_sub b hb).1
  have hA'card : #A' = q' * s' := by
    rw [Finset.card_biUnion hCA_disj]
    calc ∑ a ∈ CA, #a = ∑ _a ∈ CA, s' := Finset.sum_congr rfl fun a ha => (hCA_sub a ha).2
      _ = q' * s' := by rw [Finset.sum_const, smul_eq_mul, hCA_card]
  have hB'card : #B' = q' * s' := by
    rw [Finset.card_biUnion hCB_disj]
    calc ∑ b ∈ CB, #b = ∑ _b ∈ CB, s' := Finset.sum_congr rfl fun b hb => (hCB_sub b hb).2
      _ = q' * s' := by rw [Finset.sum_const, smul_eq_mul, hCB_card]
  have hA'rem : (#(A \ A') : ℝ) ≤ η * #A := by
    have h := Finset.card_sdiff_add_card_eq_card hA'sub
    have hr : (#(A \ A') : ℝ) + (#A' : ℝ) = (#A : ℝ) := by exact_mod_cast h
    rw [hA'card] at hr; rw [hAs] at hr ⊢
    push_cast at hr
    linarith
  have hB'rem : (#(B \ B') : ℝ) ≤ η * #B := by
    have h := Finset.card_sdiff_add_card_eq_card hB'sub
    have hr : (#(B \ B') : ℝ) + (#B' : ℝ) = (#B : ℝ) := by exact_mod_cast h
    rw [hB'card] at hr; rw [hBs] at hr ⊢
    push_cast at hr
    linarith
  have hpert := sDens_perturb G hp hD hη0 hη4 hup hA'sub hB'sub hA'rem hB'rem
    (by rw [hAs]; exact hs_big) (by rw [hBs]; exact hs_big)
    (by rw [hAs]; exact hs_min) (by rw [hBs]; exact hs_min)
  have hmean := pair_energy_avg G hp hq' hs' hCA_card hCB_card
    (fun a ha => (hCA_sub a ha).2) (fun b hb => (hCB_sub b hb).2) hCA_disj hCB_disj
  have hcs := mean_sq_ge_sq_mean (CA ×ˢ CB) (fun e => sDens G p e.1 e.2)
    (by rw [Finset.card_product, hCA_card, hCB_card]; positivity)
  rw [Finset.card_product, hCA_card, hCB_card, Finset.sum_product, Finset.sum_product] at hcs
  push_cast at hcs
  rw [← sq] at hcs
  rw [hmean] at hcs
  have hAmin : hmin ≤ #A := by
    rw [hAs]; exact hs_min.trans (by nlinarith)
  have hBmin : hmin ≤ #B := by
    rw [hBs]; exact hs_min.trans (by nlinarith)
  have hsq := sq_sub_ge_of_abs_le (sDens_nonneg G hp.le A B) (hup A B hAmin hBmin) hD hη0.le hpert
  exact hsq.trans hcs

set_option maxHeartbeats 400000 in
private lemma pair_energy_gain (G : SimpleGraph α) {p D hmin ε η : ℝ}
    (hp : 0 < p) (hD : 1 ≤ D) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hη0 : 0 < η) (hη_le : η ≤ ε ^ 2 / (24 * D))
    (hup : ∀ U W : Finset α, hmin ≤ #U → hmin ≤ #W → sDens G p U W ≤ D)
    {A B X Y : Finset α} {CA CB : Finset (Finset α)} {s q' s' : ℕ}
    (hq' : 0 < q') (hs' : 0 < s')
    (hAs : #A = s) (hBs : #B = s)
    (hs_big : 1 / η ≤ s) (hs_min : hmin ≤ η * s)
    (hCA_card : #CA = q') (hCB_card : #CB = q')
    (hCA_sub : ∀ a ∈ CA, a ⊆ A ∧ #a = s') (hCB_sub : ∀ b ∈ CB, b ⊆ B ∧ #b = s')
    (hCA_disj : (CA : Set (Finset α)).PairwiseDisjoint id)
    (hCB_disj : (CB : Set (Finset α)).PairwiseDisjoint id)
    (hrem : (s : ℝ) - (q' : ℝ) * (s' : ℝ) ≤ η * s)
    (hXA : X ⊆ A) (hYB : Y ⊆ B) (hXε : ε * s ≤ #X) (hYε : ε * s ≤ #Y)
    (hirr : ε < |sDens G p X Y - sDens G p A B|)
    (hCA_atom : ∀ a ∈ CA, a ⊆ X ∨ Disjoint a X)
    (hCB_atom : ∀ b ∈ CB, b ⊆ Y ∨ Disjoint b Y) :
    (sDens G p A B) ^ 2 + ε ^ 4 / 16 - 8 * D ^ 2 * η ≤
      (∑ a ∈ CA, ∑ b ∈ CB, (sDens G p a b) ^ 2) / ((q' : ℝ) ^ 2) := by
  classical
  have hD0 : 0 ≤ D := by linarith
  have hη_div_ε : η / ε ≤ ε / (24 * D) := by
    rw [div_le_div_iff₀ hε0 (by positivity)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 24 * D)).mp hη_le
    nlinarith
  have hη4 : η ≤ 1 / 4 := by
    have h1 : ε ^ 2 ≤ 1 / 16 := by nlinarith
    have h2 : ε ^ 2 / (24 * D) ≤ (1 / 16) / 24 :=
      div_le_div₀ (by positivity) h1 (by positivity) (by linarith)
    linarith
  have hη'4 : η / ε ≤ 1 / 4 := by
    have : ε / (24 * D) ≤ (1 / 4) / 24 :=
      div_le_div₀ (by positivity) hε4 (by positivity) (by linarith)
    linarith
  have hη'0 : 0 < η / ε := div_pos hη0 hε0
  -- Generalize CAX, CBY as plain variables (not let-bindings) so tactics stay fast!
  obtain ⟨CAX, hCAX_def⟩ : ∃ S : Finset (Finset α), S = CA.filter (· ⊆ X) := ⟨_, rfl⟩
  obtain ⟨CBY, hCBY_def⟩ : ∃ S : Finset (Finset α), S = CB.filter (· ⊆ Y) := ⟨_, rfl⟩
  obtain ⟨A', hA'_def⟩ : ∃ S : Finset α, S = CA.biUnion id := ⟨_, rfl⟩
  obtain ⟨B', hB'_def⟩ : ∃ S : Finset α, S = CB.biUnion id := ⟨_, rfl⟩
  obtain ⟨X', hX'_def⟩ : ∃ S : Finset α, S = CAX.biUnion id := ⟨_, rfl⟩
  obtain ⟨Y', hY'_def⟩ : ∃ S : Finset α, S = CBY.biUnion id := ⟨_, rfl⟩
  have hCAX_sub : CAX ⊆ CA := hCAX_def ▸ Finset.filter_subset _ _
  have hCBY_sub : CBY ⊆ CB := hCBY_def ▸ Finset.filter_subset _ _
  have hA'sub : A' ⊆ A := hA'_def ▸ Finset.biUnion_subset.mpr fun a ha => (hCA_sub a ha).1
  have hB'sub : B' ⊆ B := hB'_def ▸ Finset.biUnion_subset.mpr fun b hb => (hCB_sub b hb).1
  have hX'sub : X' ⊆ X := by
    rw [hX'_def]; refine Finset.biUnion_subset.mpr fun a ha => ?_
    rw [hCAX_def] at ha; exact (Finset.mem_filter.mp ha).2
  have hY'sub : Y' ⊆ Y := by
    rw [hY'_def]; refine Finset.biUnion_subset.mpr fun b hb => ?_
    rw [hCBY_def] at hb; exact (Finset.mem_filter.mp hb).2
  have hX'_eq : X \ X' ⊆ A \ A' := by
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨hXA hv.1, fun hvA' => hv.2 ?_⟩
    rw [hA'_def] at hvA'
    obtain ⟨a, haCA, hva⟩ := Finset.mem_biUnion.mp hvA'
    rcases hCA_atom a haCA with haX | haD
    · rw [hX'_def]
      exact Finset.mem_biUnion.mpr ⟨a, hCAX_def ▸ Finset.mem_filter.mpr ⟨haCA, haX⟩, hva⟩
    · exact absurd hv.1 (Finset.disjoint_left.mp haD hva)
  have hY'_eq : Y \ Y' ⊆ B \ B' := by
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨hYB hv.1, fun hvB' => hv.2 ?_⟩
    rw [hB'_def] at hvB'
    obtain ⟨b, hbCB, hvb⟩ := Finset.mem_biUnion.mp hvB'
    rcases hCB_atom b hbCB with hbY | hbD
    · rw [hY'_def]
      exact Finset.mem_biUnion.mpr ⟨b, hCBY_def ▸ Finset.mem_filter.mpr ⟨hbCB, hbY⟩, hvb⟩
    · exact absurd hv.1 (Finset.disjoint_left.mp hbD hvb)
  have hA'card : #A' = q' * s' := by
    rw [hA'_def, Finset.card_biUnion hCA_disj]
    calc ∑ a ∈ CA, #a = ∑ _a ∈ CA, s' := Finset.sum_congr rfl fun a ha => (hCA_sub a ha).2
      _ = q' * s' := by rw [Finset.sum_const, smul_eq_mul, hCA_card]
  have hB'card : #B' = q' * s' := by
    rw [hB'_def, Finset.card_biUnion hCB_disj]
    calc ∑ b ∈ CB, #b = ∑ _b ∈ CB, s' := Finset.sum_congr rfl fun b hb => (hCB_sub b hb).2
      _ = q' * s' := by rw [Finset.sum_const, smul_eq_mul, hCB_card]
  have hA'rem : (#(A \ A') : ℝ) ≤ η * #A := by
    have hr : (#(A \ A') : ℝ) + (#A' : ℝ) = (#A : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hA'sub
    rw [hA'card] at hr; rw [hAs] at hr ⊢; push_cast at hr; linarith
  have hB'rem : (#(B \ B') : ℝ) ≤ η * #B := by
    have hr : (#(B \ B') : ℝ) + (#B' : ℝ) = (#B : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hB'sub
    rw [hB'card] at hr; rw [hBs] at hr ⊢; push_cast at hr; linarith
  have hX'rem : (#(X \ X') : ℝ) ≤ (η / ε) * #X := by
    have h1 : (#(X \ X') : ℝ) ≤ (#(A \ A') : ℝ) := by exact_mod_cast Finset.card_le_card hX'_eq
    have h2 : η * s = (η / ε) * (ε * s) := by field_simp [hε0.ne']
    rw [hAs] at hA'rem
    calc (#(X \ X') : ℝ) ≤ η * s := h1.trans hA'rem
      _ = (η / ε) * (ε * s) := h2
      _ ≤ (η / ε) * #X := mul_le_mul_of_nonneg_left hXε hη'0.le
  have hY'rem : (#(Y \ Y') : ℝ) ≤ (η / ε) * #Y := by
    have h1 : (#(Y \ Y') : ℝ) ≤ (#(B \ B') : ℝ) := by exact_mod_cast Finset.card_le_card hY'_eq
    have h2 : η * s = (η / ε) * (ε * s) := by field_simp [hε0.ne']
    rw [hBs] at hB'rem
    calc (#(Y \ Y') : ℝ) ≤ η * s := h1.trans hB'rem
      _ = (η / ε) * (ε * s) := h2
      _ ≤ (η / ε) * #Y := mul_le_mul_of_nonneg_left hYε hη'0.le
  have hXbig : 1 / (η / ε) ≤ #X := by
    have : 1 / (η / ε) = ε * (1 / η) := by field_simp [hε0.ne', hη0.ne']
    rw [this]; exact (mul_le_mul_of_nonneg_left hs_big hε0.le).trans hXε
  have hYbig : 1 / (η / ε) ≤ #Y := by
    have : 1 / (η / ε) = ε * (1 / η) := by field_simp [hε0.ne', hη0.ne']
    rw [this]; exact (mul_le_mul_of_nonneg_left hs_big hε0.le).trans hYε
  have hXmin : hmin ≤ (η / ε) * #X := by
    have : η * s = (η / ε) * (ε * s) := by field_simp [hε0.ne']
    exact hs_min.trans (this ▸ mul_le_mul_of_nonneg_left hXε hη'0.le)
  have hYmin : hmin ≤ (η / ε) * #Y := by
    have : η * s = (η / ε) * (ε * s) := by field_simp [hε0.ne']
    exact hs_min.trans (this ▸ mul_le_mul_of_nonneg_left hYε hη'0.le)
  have hpertAB := sDens_perturb G hp hD0 hη0 hη4 hup hA'sub hB'sub hA'rem hB'rem
    (by rw [hAs]; exact hs_big) (by rw [hBs]; exact hs_big)
    (by rw [hAs]; exact hs_min) (by rw [hBs]; exact hs_min)
  have hpertXY := sDens_perturb G hp hD0 hη'0 hη'4 hup hX'sub hY'sub hX'rem hY'rem
    hXbig hYbig hXmin hYmin
  have h4Dη' : 4 * D * (η / ε) ≤ ε / 6 := by
    have hDne : D ≠ 0 := by linarith
    calc 4 * D * (η / ε) ≤ 4 * D * (ε / (24 * D)) := mul_le_mul_of_nonneg_left hη_div_ε (by positivity)
      _ = ε / 6 := by field_simp [hDne]; ring
  have h4Dη : 4 * D * η ≤ ε / 6 := by
    have : η ≤ η / ε := by rw [le_div_iff₀ hε0]; nlinarith
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans h4Dη'
  have hdiff_ge : ε / 2 ≤ |sDens G p X' Y' - sDens G p A' B'| := by
    have h1 := abs_sub_le (sDens G p X Y) (sDens G p X' Y') (sDens G p A B)
    have h2 := abs_sub_le (sDens G p X' Y') (sDens G p A' B') (sDens G p A B)
    rw [abs_sub_comm (sDens G p X Y) (sDens G p X' Y')] at h1
    linarith
  have hX'card : #X' = #CAX * s' := by
    rw [hX'_def, Finset.card_biUnion (hCA_disj.subset hCAX_sub)]
    calc ∑ a ∈ CAX, #a = ∑ _a ∈ CAX, s' := Finset.sum_congr rfl fun a ha => (hCA_sub a (hCAX_sub ha)).2
      _ = #CAX * s' := by rw [Finset.sum_const, smul_eq_mul]
  have hY'card : #Y' = #CBY * s' := by
    rw [hY'_def, Finset.card_biUnion (hCB_disj.subset hCBY_sub)]
    calc ∑ b ∈ CBY, #b = ∑ _b ∈ CBY, s' := Finset.sum_congr rfl fun b hb => (hCB_sub b (hCBY_sub hb)).2
      _ = #CBY * s' := by rw [Finset.sum_const, smul_eq_mul]
  have hs_pos : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs_big
  have hX'_ge : (ε / 2) * s ≤ #X' := by
    have hr : (#(X \ X') : ℝ) + (#X' : ℝ) = (#X : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hX'sub
    have h1 : (1 - η / ε) * #X ≤ #X' := by linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 - η / ε := by linarith
    calc (ε / 2) * s = (1 / 2) * (ε * s) := by ring
      _ ≤ (1 - η / ε) * #X := mul_le_mul h2 hXε (by positivity) (by linarith)
      _ ≤ #X' := h1
  have hY'_ge : (ε / 2) * s ≤ #Y' := by
    have hr : (#(Y \ Y') : ℝ) + (#Y' : ℝ) = (#Y : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hY'sub
    have h1 : (1 - η / ε) * #Y ≤ #Y' := by linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 - η / ε := by linarith
    calc (ε / 2) * s = (1 / 2) * (ε * s) := by ring
      _ ≤ (1 - η / ε) * #Y := mul_le_mul h2 hYε (by positivity) (by linarith)
      _ ≤ #Y' := h1
  have hCAX_pos : 0 < #CAX := by
    by_contra h0
    have h0' : #CAX = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hX'card
    have : (#X' : ℝ) = 0 := by exact_mod_cast hX'card
    have : 0 < (ε / 2) * s := by positivity
    linarith
  have hCBY_pos : 0 < #CBY := by
    by_contra h0
    have h0' : #CBY = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hY'card
    have : (#Y' : ℝ) = 0 := by exact_mod_cast hY'card
    have : 0 < (ε / 2) * s := by positivity
    linarith
  have hA'le : (#A' : ℝ) ≤ s := by rw [← hAs]; exact_mod_cast Finset.card_le_card hA'sub
  have hB'le : (#B' : ℝ) ≤ s := by rw [← hBs]; exact_mod_cast Finset.card_le_card hB'sub
  have hs'pos : (0 : ℝ) < s' := by exact_mod_cast hs'
  have hq'pos : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hCAX_ratio : ε / 2 ≤ (#CAX : ℝ) / (q' : ℝ) := by
    rw [le_div_iff₀ hq'pos]
    have h1 : (ε / 2) * ((q' : ℝ) * s') ≤ (#CAX : ℝ) * s' := by
      have hA'r : (#A' : ℝ) = (q' : ℝ) * s' := by exact_mod_cast hA'card
      have hX'r : (#X' : ℝ) = (#CAX : ℝ) * s' := by exact_mod_cast hX'card
      calc (ε / 2) * ((q' : ℝ) * s') = (ε / 2) * #A' := by rw [hA'r]
        _ ≤ (ε / 2) * s := mul_le_mul_of_nonneg_left hA'le (by linarith)
        _ ≤ #X' := hX'_ge
        _ = (#CAX : ℝ) * s' := hX'r
    exact le_of_mul_le_mul_right (by linarith) hs'pos
  have hCBY_ratio : ε / 2 ≤ (#CBY : ℝ) / (q' : ℝ) := by
    rw [le_div_iff₀ hq'pos]
    have h1 : (ε / 2) * ((q' : ℝ) * s') ≤ (#CBY : ℝ) * s' := by
      have hB'r : (#B' : ℝ) = (q' : ℝ) * s' := by exact_mod_cast hB'card
      have hY'r : (#Y' : ℝ) = (#CBY : ℝ) * s' := by exact_mod_cast hY'card
      calc (ε / 2) * ((q' : ℝ) * s') = (ε / 2) * #B' := by rw [hB'r]
        _ ≤ (ε / 2) * s := mul_le_mul_of_nonneg_left hB'le (by linarith)
        _ ≤ #Y' := hY'_ge
        _ = (#CBY : ℝ) * s' := hY'r
    exact le_of_mul_le_mul_right (by linarith) hs'pos
  have hI_mean : (∑ a ∈ CA, ∑ b ∈ CB, sDens G p a b) / ((q' : ℝ) ^ 2) = sDens G p A' B' := by
    rw [hA'_def, hB'_def]
    exact pair_energy_avg G hp hq' hs' hCA_card hCB_card
      (fun a ha => (hCA_sub a ha).2) (fun b hb => (hCB_sub b hb).2) hCA_disj hCB_disj
  have hJ_mean : (∑ a ∈ CAX, ∑ b ∈ CBY, sDens G p a b) / ((#CAX : ℝ) * (#CBY : ℝ)) = sDens G p X' Y' := by
    have hsum_e : ∑ a ∈ CAX, ∑ b ∈ CBY, eCount G a b = eCount G X' Y' := by
      rw [hX'_def, hY'_def, eCount_biUnion_left G CAX id (hCA_disj.subset hCAX_sub)]
      exact Finset.sum_congr rfl fun a _ =>
        (eCount_biUnion_right G a CBY id (hCB_disj.subset hCBY_sub)).symm
    have hsum_d : ∑ a ∈ CAX, ∑ b ∈ CBY, sDens G p a b =
        (∑ a ∈ CAX, ∑ b ∈ CBY, eCount G a b) / ((s' : ℝ) * (s' : ℝ) * p) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b hb => ?_
      unfold sDens
      rw [(hCA_sub a (hCAX_sub ha)).2, (hCB_sub b (hCBY_sub hb)).2]
    rw [hsum_d, hsum_e]; unfold sDens; rw [hX'card, hY'card]; push_cast
    have h1 : (0 : ℝ) < #CAX := by exact_mod_cast hCAX_pos
    have h2 : (0 : ℝ) < #CBY := by exact_mod_cast hCBY_pos
    field_simp [h1.ne', h2.ne', hs'pos.ne', hp.ne']
  have hJI : CAX ×ˢ CBY ⊆ CA ×ˢ CB := Finset.product_subset_product hCAX_sub hCBY_sub
  have hCAX_rpos : (0 : ℝ) < (#CAX : ℝ) := by exact_mod_cast hCAX_pos
  have hCBY_rpos : (0 : ℝ) < (#CBY : ℝ) := by exact_mod_cast hCBY_pos
  have hJpos : (0 : ℝ) < (#CAX : ℝ) * (#CBY : ℝ) := mul_pos hCAX_rpos hCBY_rpos
  have hq2pos : (0 : ℝ) < (q' : ℝ) ^ 2 := pow_pos hq'pos 2
  have hWI : 0 < ∑ _e ∈ CA ×ˢ CB, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, hCA_card, hCB_card]
    push_cast; rw [← sq]; exact hq2pos
  have hWJ : 0 < ∑ _e ∈ CAX ×ˢ CBY, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product]; push_cast; exact hJpos
  have hcs := weighted_sq_sub_mean_sq (CA ×ˢ CB) (CAX ×ˢ CBY) hJI (fun _ => 1)
    (fun e => sDens G p e.1 e.2) (fun _ _ => zero_le_one) hWI hWJ
  have hW_I : (∑ _e ∈ CA ×ˢ CB, (1 : ℝ)) = (q' : ℝ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, hCA_card, hCB_card]; push_cast; ring
  have hW_J : (∑ _e ∈ CAX ×ˢ CBY, (1 : ℝ)) = (#CAX : ℝ) * (#CBY : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product]; push_cast; rfl
  have hS_I : (∑ e ∈ CA ×ˢ CB, (1 : ℝ) * sDens G p e.1 e.2) = (q' : ℝ) ^ 2 * sDens G p A' B' := by
    have h1 : (∑ e ∈ CA ×ˢ CB, (1 : ℝ) * sDens G p e.1 e.2) = ∑ a ∈ CA, ∑ b ∈ CB, sDens G p a b := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => one_mul _
    rw [h1]; exact (div_eq_iff hq2pos.ne').mp hI_mean |>.trans (mul_comm _ _)
  have hS_J : (∑ e ∈ CAX ×ˢ CBY, (1 : ℝ) * sDens G p e.1 e.2) =
      ((#CAX : ℝ) * (#CBY : ℝ)) * sDens G p X' Y' := by
    have h1 : (∑ e ∈ CAX ×ˢ CBY, (1 : ℝ) * sDens G p e.1 e.2) = ∑ a ∈ CAX, ∑ b ∈ CBY, sDens G p a b := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => one_mul _
    rw [h1]; exact (div_eq_iff hJpos.ne').mp hJ_mean |>.trans (mul_comm _ _)
  have hSq_I : (∑ e ∈ CA ×ˢ CB, (1 : ℝ) * (sDens G p e.1 e.2) ^ 2) =
      ∑ a ∈ CA, ∑ b ∈ CB, (sDens G p a b) ^ 2 := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => one_mul _
  rw [hW_I, hW_J, hS_I, hS_J, hSq_I] at hcs
  have hcs2 : ((#CAX : ℝ) * (#CBY : ℝ)) * (sDens G p X' Y' - sDens G p A' B') ^ 2 ≤
      (∑ a ∈ CA, ∑ b ∈ CB, (sDens G p a b) ^ 2) - (q' : ℝ) ^ 2 * (sDens G p A' B') ^ 2 := by
    rw [mul_div_cancel_left₀ _ hJpos.ne', mul_div_cancel_left₀ _ hq2pos.ne'] at hcs
    have : ((q' : ℝ) ^ 2 * sDens G p A' B') ^ 2 / (q' : ℝ) ^ 2 = (q' : ℝ) ^ 2 * (sDens G p A' B') ^ 2 := by
      field_simp [hq2pos.ne']
    linarith
  have hdiv : (((#CAX : ℝ) * (#CBY : ℝ)) / ((q' : ℝ) ^ 2)) * (sDens G p X' Y' - sDens G p A' B') ^ 2 ≤
      (∑ a ∈ CA, ∑ b ∈ CB, (sDens G p a b) ^ 2) / ((q' : ℝ) ^ 2) - (sDens G p A' B') ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hcs2 hq2pos.le
    rw [sub_div, mul_div_cancel_left₀ _ hq2pos.ne'] at h1
    have h2 : (#CAX : ℝ) * (#CBY : ℝ) * (sDens G p X' Y' - sDens G p A' B') ^ 2 / (q' : ℝ) ^ 2 =
        ((#CAX : ℝ) * (#CBY : ℝ) / (q' : ℝ) ^ 2) * (sDens G p X' Y' - sDens G p A' B') ^ 2 := by ring
    linarith
  have hgain : ε ^ 4 / 16 ≤
      ((#CAX : ℝ) * (#CBY : ℝ) / ((q' : ℝ) ^ 2)) * (sDens G p X' Y' - sDens G p A' B') ^ 2 := by
    have h1 : ε ^ 2 / 4 ≤ (#CAX : ℝ) * (#CBY : ℝ) / ((q' : ℝ) ^ 2) := by
      have : (#CAX : ℝ) * (#CBY : ℝ) / ((q' : ℝ) ^ 2) = ((#CAX : ℝ) / q') * ((#CBY : ℝ) / q') := by ring
      rw [this]
      calc ε ^ 2 / 4 = (ε / 2) * (ε / 2) := by ring
        _ ≤ ((#CAX : ℝ) / q') * ((#CBY : ℝ) / q') :=
            mul_le_mul hCAX_ratio hCBY_ratio (by linarith) (div_nonneg hCAX_rpos.le hq'pos.le)
    have h2 : ε ^ 2 / 4 ≤ (sDens G p X' Y' - sDens G p A' B') ^ 2 := by
      rw [← sq_abs (sDens G p X' Y' - sDens G p A' B')]
      calc ε ^ 2 / 4 = (ε / 2) ^ 2 := by ring
        _ ≤ |sDens G p X' Y' - sDens G p A' B'| ^ 2 :=
            pow_le_pow_left₀ (by linarith) hdiff_ge 2
    have h1_nn : 0 ≤ (#CAX : ℝ) * (#CBY : ℝ) / ((q' : ℝ) ^ 2) := div_nonneg hJpos.le hq2pos.le
    calc ε ^ 4 / 16 = (ε ^ 2 / 4) * (ε ^ 2 / 4) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (div_nonneg (sq_nonneg ε) (by norm_num)) h1_nn
  have hη1 : η ≤ 1 := by linarith only [hη4]
  have hAmin : hmin ≤ #A := by
    rw [hAs]
    exact hs_min.trans (by calc η * s ≤ 1 * s := mul_le_mul_of_nonneg_right hη1 hs_pos.le
      _ = s := one_mul _)
  have hBmin : hmin ≤ #B := by
    rw [hBs]
    exact hs_min.trans (by calc η * s ≤ 1 * s := mul_le_mul_of_nonneg_right hη1 hs_pos.le
      _ = s := one_mul _)
  have hsq := sq_sub_ge_of_abs_le (sDens_nonneg G hp.le A B) (hup A B hAmin hBmin) hD0 hη0.le hpertAB
  linarith only [hdiv, hgain, hsq]

private def isSparseReg (G : SimpleGraph α) (p ε : ℝ) (A B : Finset α) : Prop :=
  ∀ A' ⊆ A, ∀ B' ⊆ B, ε * #A ≤ #A' → ε * #B ≤ #B' → |sDens G p A' B' - sDens G p A B| ≤ ε

private noncomputable def energy2 (G₁ G₂ : SimpleGraph α) (p : ℝ) (P : Finset (Finset α)) : ℝ :=
  open scoped Classical in
  (∑ A ∈ P, ∑ B ∈ P, if A ≠ B then (sDens G₁ p A B) ^ 2 + (sDens G₂ p A B) ^ 2 else 0) / (#P : ℝ) ^ 2

private lemma energy2_nonneg (G₁ G₂ : SimpleGraph α) (p : ℝ) (P : Finset (Finset α)) :
    0 ≤ energy2 G₁ G₂ p P := by
  classical
  unfold energy2
  apply div_nonneg _ (sq_nonneg _)
  refine Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => ?_
  split_ifs <;> positivity

private lemma energy2_le (G₁ G₂ : SimpleGraph α) {p D hmin : ℝ} (hp : 0 < p)
    (hup₁ : ∀ U W : Finset α, hmin ≤ #U → hmin ≤ #W → sDens G₁ p U W ≤ D)
    (hup₂ : ∀ U W : Finset α, hmin ≤ #U → hmin ≤ #W → sDens G₂ p U W ≤ D)
    {P : Finset (Finset α)} (hPmin : ∀ A ∈ P, hmin ≤ #A) :
    energy2 G₁ G₂ p P ≤ 2 * D ^ 2 := by
  classical
  unfold energy2
  by_cases hP0 : #P = 0
  · simp [hP0]; positivity
  · have hPpos : (0 : ℝ) < (#P : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hPpos]
    calc ∑ A ∈ P, ∑ B ∈ P, (if A ≠ B then sDens G₁ p A B ^ 2 + sDens G₂ p A B ^ 2 else 0)
        ≤ ∑ _A ∈ P, ∑ _B ∈ P, (2 * D ^ 2) := by
          refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun B hB => ?_
          split_ifs
          · have h1 := hup₁ A B (hPmin A hA) (hPmin B hB)
            have h2 := hup₂ A B (hPmin A hA) (hPmin B hB)
            have h1n := sDens_nonneg G₁ hp.le A B
            have h2n := sDens_nonneg G₂ hp.le A B
            have s1 : sDens G₁ p A B ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h1n h1 2
            have s2 : sDens G₂ p A B ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h2n h2 2
            linarith
          · positivity
      _ = 2 * D ^ 2 * (#P : ℝ) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- Single refinement step of the 2-color Sparse Regularity Lemma. -/
private lemma sparse_reg_step (G₁ G₂ : SimpleGraph α) {p D hmin ε : ℝ}
    (hp : 0 < p) (hD : 1 ≤ D) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hup₁ : ∀ U W : Finset α, hmin ≤ #U → hmin ≤ #W → sDens G₁ p U W ≤ D)
    (hup₂ : ∀ U W : Finset α, hmin ≤ #U → hmin ≤ #W → sDens G₂ p U W ≤ D)
    {P : Finset (Finset α)} {m s : ℕ} (hm : 1 ≤ m)
    (hPcard : #P = m) (hPsz : ∀ A ∈ P, #A = s)
    (hPdisj : (P : Set (Finset α)).PairwiseDisjoint id)
    (hη_big : 1 / (ε ^ 5 / (2000 * D ^ 2)) ≤ s)
    (hη_min : hmin ≤ (ε ^ 5 / (2000 * D ^ 2)) * s)
    (hq_le_s' : Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / (ε ^ 5 / (2000 * D ^ 2))) + 2 ^ (4 * m) + 2 ≤
      s / (Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / (ε ^ 5 / (2000 * D ^ 2))) + 2 ^ (4 * m) + 2))
    (hirr : open scoped Classical in
      ε * (m : ℝ) ^ 2 < #((P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧ ¬ (isSparseReg G₁ p ε e.1 e.2 ∧ isSparseReg G₂ p ε e.1 e.2))) :
    let η : ℝ := ε ^ 5 / (2000 * D ^ 2)
    let q_tot : ℕ := Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) + 2 ^ (4 * m) + 2
    let q' : ℕ := q_tot - 2 ^ (4 * m)
    let s' : ℕ := s / q_tot
    ∃ C : Finset α → Finset (Finset α),
      (∀ A ∈ P, #(C A) = q' ∧ (∀ c ∈ C A, c ⊆ A ∧ #c = s') ∧ (C A : Set (Finset α)).PairwiseDisjoint id) ∧
      (1 - η) * s ≤ (q' : ℝ) * (s' : ℝ) ∧
      #(P.biUnion C) = m * q' ∧
      ((P.biUnion C : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id ∧
      energy2 G₁ G₂ p P + ε ^ 5 / 32 ≤ energy2 G₁ G₂ p (P.biUnion C) := by
  classical
  set η : ℝ := ε ^ 5 / (2000 * D ^ 2)
  set q_tot : ℕ := Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) + 2 ^ (4 * m) + 2
  set q' : ℕ := q_tot - 2 ^ (4 * m)
  set s' : ℕ := s / q_tot
  have hD0 : 0 ≤ D := by linarith
  have hη0 : 0 < η := by positivity
  have hη_le_eps2 : η ≤ ε ^ 2 / (24 * D) := by
    have h1 : ε ^ 5 ≤ ε ^ 2 := by
      have hε1 : ε ≤ 1 := by linarith
      calc ε ^ 5 = ε ^ 2 * ε ^ 3 := by ring
        _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε0.le hε1) (sq_nonneg ε)
        _ = ε ^ 2 := mul_one _
    have h2 : 24 * D ≤ 2000 * D ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  have hη4 : η ≤ 1 / 4 := by
    have h1 : ε ^ 5 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    have h2 : 4 ≤ 2000 * D ^ 2 := by nlinarith
    calc η = ε ^ 5 / (2000 * D ^ 2) := rfl
      _ ≤ 1 / 4 := div_le_div₀ zero_le_one h1 (by norm_num) h2
  have hq'_ge2 : 2 ≤ q' := by dsimp only [q', q_tot]; omega
  have hq'_pos : 0 < q' := by omega
  have hq_tot_ge2 : 2 ≤ q_tot := by
    have : 2 ≤ Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) + 2 ^ (4 * m) + 2 := Nat.le_add_left 2 _
    exact this
  have hq_tot_pos : 0 < q_tot := by omega
  have hs'_pos : 0 < s' := lt_of_lt_of_le hq_tot_pos hq_le_s'
  have hq'_mul_le : q' * s' + 2 ^ (4 * m) * s' ≤ s := by
    have : q' + 2 ^ (4 * m) = q_tot := by dsimp only [q', q_tot]; omega
    rw [← add_mul, this]
    exact Nat.mul_div_le s q_tot
  have hrem : (s : ℝ) - (q' : ℝ) * (s' : ℝ) ≤ η * s := by
    have hdiv : q_tot * s' + s % q_tot = s := Nat.div_add_mod s q_tot
    have hmod : s % q_tot < q_tot := Nat.mod_lt s hq_tot_pos
    have hq_add : q' + 2 ^ (4 * m) = q_tot := by dsimp only [q', q_tot]; omega
    have hdiff_nat : s - q' * s' = 2 ^ (4 * m) * s' + s % q_tot := by
      have h1 : q_tot * s' = q' * s' + 2 ^ (4 * m) * s' := by rw [← hq_add, add_mul]
      omega
    have hdiff_le : s - q' * s' ≤ (2 ^ (4 * m) + 1) * s' := by
      have : s % q_tot ≤ s' := le_trans (le_of_lt hmod) hq_le_s'
      rw [hdiff_nat]; nlinarith
    have hq_ge : ((2 ^ (4 * m) : ℝ) + 1) / η ≤ (q_tot : ℝ) := by
      have hceil : ((2 ^ (4 * m) : ℝ) + 1) / η ≤ Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) := Nat.le_ceil _
      have hq_nat : Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) ≤ q_tot :=
        le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      exact hceil.trans (by exact_mod_cast hq_nat)
    have hmul_s' : (q_tot : ℝ) * (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.mul_div_le s q_tot
    have h1 : ((2 ^ (4 * m) : ℝ) + 1) * (s' : ℝ) ≤ η * (s : ℝ) := by
      have h2 : ((2 ^ (4 * m) : ℝ) + 1) ≤ η * (q_tot : ℝ) := (div_le_iff₀' hη0).mp hq_ge
      calc ((2 ^ (4 * m) : ℝ) + 1) * (s' : ℝ)
          ≤ (η * (q_tot : ℝ)) * (s' : ℝ) := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = η * ((q_tot : ℝ) * (s' : ℝ)) := by ring
        _ ≤ η * (s : ℝ) := mul_le_mul_of_nonneg_left hmul_s' hη0.le
    have hsub_le : (s : ℝ) - (q' : ℝ) * (s' : ℝ) ≤ ((2 ^ (4 * m) : ℝ) + 1) * (s' : ℝ) := by
      have hle' : q' * s' ≤ s := le_trans (Nat.le_add_right _ _) hq'_mul_le
      have hcast : ((s - q' * s' : ℕ) : ℝ) = (s : ℝ) - (q' : ℝ) * (s' : ℝ) := by
        rw [Nat.cast_sub hle', Nat.cast_mul]
      rw [← hcast]
      exact_mod_cast hdiff_le
    exact hsub_le.trans h1
  -- Pick witnessing subsets for every irregular pair in G₁ and G₂
  have hwit : ∀ (G : SimpleGraph α) (A B : Finset α),
      ∃ (X Y : Finset α), ¬ isSparseReg G p ε A B →
        X ⊆ A ∧ Y ⊆ B ∧ ε * #A ≤ #X ∧ ε * #B ≤ #Y ∧ ε < |sDens G p X Y - sDens G p A B| := by
    intro G A B
    by_cases h : isSparseReg G p ε A B
    · exact ⟨∅, ∅, fun hn => absurd h hn⟩
    · unfold isSparseReg at h
      push Not at h
      obtain ⟨X, hXA, Y, hYB, hXε, hYε, hgt⟩ := h
      exact ⟨X, Y, fun _ => ⟨hXA, hYB, hXε, hYε, hgt⟩⟩
  choose X₁ Y₁ hW₁ using fun A B => hwit G₁ A B
  choose X₂ Y₂ hW₂ using fun A B => hwit G₂ A B
  -- Family of ≤ 4m witnessing subsets inside each A ∈ P
  let fam : Finset α → Finset (Finset α) := fun A =>
    P.image (fun B => X₁ A B) ∪ P.image (fun B => Y₁ B A) ∪
    (P.image (fun B => X₂ A B) ∪ P.image (fun B => Y₂ B A))
  have hfam_card : ∀ A ∈ P, #(fam A) ≤ 4 * m := by
    intro A _
    dsimp only [fam]
    have h1 := Finset.card_union_le (P.image (fun B => X₁ A B) ∪ P.image (fun B => Y₁ B A))
      (P.image (fun B => X₂ A B) ∪ P.image (fun B => Y₂ B A))
    have h2 := Finset.card_union_le (P.image (fun B => X₁ A B)) (P.image (fun B => Y₁ B A))
    have h3 := Finset.card_union_le (P.image (fun B => X₂ A B)) (P.image (fun B => Y₂ B A))
    have i1 : #(P.image (fun B => X₁ A B)) ≤ m := hPcard ▸ Finset.card_image_le
    have i2 : #(P.image (fun B => Y₁ B A)) ≤ m := hPcard ▸ Finset.card_image_le
    have i3 : #(P.image (fun B => X₂ A B)) ≤ m := hPcard ▸ Finset.card_image_le
    have i4 : #(P.image (fun B => Y₂ B A)) ≤ m := hPcard ▸ Finset.card_image_le
    omega
  have hchunk : ∀ A : {x // x ∈ P}, ∃ CA : Finset (Finset α),
      #CA = q' ∧ (∀ c ∈ CA, c ⊆ A.1 ∧ #c = s') ∧ (CA : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ c ∈ CA, ∀ X ∈ fam A.1, c ⊆ X ∨ Disjoint c X) := by
    intro ⟨A, hA⟩
    exact atom_chunk_finset A (fam A) (4 * m) s' q'
      (hfam_card A hA) hs'_pos (by rw [hPsz A hA]; exact hq'_mul_le)
  let C : Finset α → Finset (Finset α) := fun A =>
    if hA : A ∈ P then (hchunk ⟨A, hA⟩).choose else ∅
  have hC : ∀ A, A ∈ P →
      #(C A) = q' ∧ (∀ c ∈ C A, c ⊆ A ∧ #c = s') ∧ ((C A) : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ c ∈ C A, ∀ X ∈ fam A, c ⊆ X ∨ Disjoint c X) := by
    intro A hA
    dsimp only [C]
    rw [dif_pos hA]
    exact (hchunk ⟨A, hA⟩).choose_spec
  have hC_pdisj : (P : Set (Finset α)).PairwiseDisjoint C := by
    intro A hA B hB hne
    change Disjoint (C A) (C B)
    rw [Finset.disjoint_left]
    intro c hcA hcB
    have h1 := ((hC A hA).2.1 c hcA).1
    have h2 := ((hC B hB).2.1 c hcB).1
    have hsz := ((hC A hA).2.1 c hcA).2
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #c)
    exact Finset.disjoint_left.mp (hPdisj hA hB hne) (h1 hv) (h2 hv)
  have hP'_card : #(P.biUnion C) = m * q' := by
    rw [Finset.card_biUnion hC_pdisj]
    calc ∑ A ∈ P, #(C A) = ∑ _A ∈ P, q' := Finset.sum_congr rfl fun A hA => (hC A hA).1
      _ = m * q' := by rw [Finset.sum_const, smul_eq_mul, hPcard]
  have hP'_disj : ((P.biUnion C : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint c₁ c₂
    obtain ⟨A₁, hA₁, hc₁'⟩ := Finset.mem_biUnion.mp hc₁
    obtain ⟨A₂, hA₂, hc₂'⟩ := Finset.mem_biUnion.mp hc₂
    by_cases hA : A₁ = A₂
    · subst hA; exact (hC A₁ hA₁).2.2.1 hc₁' hc₂' hne
    · exact (hPdisj hA₁ hA₂ hA).mono ((hC A₁ hA₁).2.1 c₁ hc₁').1 ((hC A₂ hA₂).2.1 c₂ hc₂').1
  refine ⟨C, fun A hA => ⟨(hC A hA).1, (hC A hA).2.1, (hC A hA).2.2.1⟩,
    by linarith, hP'_card, hP'_disj, ?_⟩
  -- Energy comparison
  set Irr := (P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧ ¬ (isSparseReg G₁ p ε e.1 e.2 ∧ isSparseReg G₂ p ε e.1 e.2)
  have hpair_lb : ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
      ((sDens G₁ p A B) ^ 2 + (sDens G₂ p A B) ^ 2 +
        (if (A, B) ∈ Irr then ε ^ 4 / 16 else 0) - 16 * D ^ 2 * η) ≤
      (∑ a ∈ C A, ∑ b ∈ C B, ((sDens G₁ p a b) ^ 2 + (sDens G₂ p a b) ^ 2)) / ((q' : ℝ) ^ 2) := by
    intro A hA B hB hne
    have hnl₁ := pair_energy_no_loss G₁ hp hD0 hη0 hη4 hup₁ hq'_pos hs'_pos (hPsz A hA) (hPsz B hB)
      hη_big hη_min (hC A hA).1 (hC B hB).1 (hC A hA).2.1 (hC B hB).2.1 (hC A hA).2.2.1 (hC B hB).2.2.1 hrem
    have hnl₂ := pair_energy_no_loss G₂ hp hD0 hη0 hη4 hup₂ hq'_pos hs'_pos (hPsz A hA) (hPsz B hB)
      hη_big hη_min (hC A hA).1 (hC B hB).1 (hC A hA).2.1 (hC B hB).2.1 (hC A hA).2.2.1 (hC B hB).2.2.1 hrem
    have hsplit : (∑ a ∈ C A, ∑ b ∈ C B, ((sDens G₁ p a b) ^ 2 + (sDens G₂ p a b) ^ 2)) / ((q' : ℝ) ^ 2) =
        (∑ a ∈ C A, ∑ b ∈ C B, (sDens G₁ p a b) ^ 2) / ((q' : ℝ) ^ 2) +
        (∑ a ∈ C A, ∑ b ∈ C B, (sDens G₂ p a b) ^ 2) / ((q' : ℝ) ^ 2) := by
      rw [← add_div]
      congr 1
      calc ∑ a ∈ C A, ∑ b ∈ C B, (sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2)
          = ∑ a ∈ C A, ((∑ b ∈ C B, sDens G₁ p a b ^ 2) + ∑ b ∈ C B, sDens G₂ p a b ^ 2) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib
        _ = _ := Finset.sum_add_distrib
    rw [hsplit]
    split_ifs with hmem
    · have hnot : ¬ (isSparseReg G₁ p ε A B ∧ isSparseReg G₂ p ε A B) := (Finset.mem_filter.mp hmem).2.2
      by_cases hr₁ : isSparseReg G₁ p ε A B
      · have hr₂ : ¬ isSparseReg G₂ p ε A B := fun h => hnot ⟨hr₁, h⟩
        obtain ⟨hX, hY, hXε, hYε, hgt⟩ := hW₂ A B hr₂
        have hXmem : X₂ A B ∈ fam A := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB))
        have hYmem : Y₂ A B ∈ fam B := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA))
        have hg₂ := pair_energy_gain G₂ hp hD hε0 hε4 hη0 hη_le_eps2 hup₂ hq'_pos hs'_pos
          (hPsz A hA) (hPsz B hB) hη_big hη_min (hC A hA).1 (hC B hB).1
          (hC A hA).2.1 (hC B hB).2.1 (hC A hA).2.2.1 (hC B hB).2.2.1 hrem
          hX hY (by rw [← hPsz A hA]; exact hXε) (by rw [← hPsz B hB]; exact hYε) hgt
          (fun a ha => (hC A hA).2.2.2 a ha _ hXmem) (fun b hb => (hC B hB).2.2.2 b hb _ hYmem)
        linarith
      · obtain ⟨hX, hY, hXε, hYε, hgt⟩ := hW₁ A B hr₁
        have hXmem : X₁ A B ∈ fam A := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB))
        have hYmem : Y₁ A B ∈ fam B := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA))
        have hg₁ := pair_energy_gain G₁ hp hD hε0 hε4 hη0 hη_le_eps2 hup₁ hq'_pos hs'_pos
          (hPsz A hA) (hPsz B hB) hη_big hη_min (hC A hA).1 (hC B hB).1
          (hC A hA).2.1 (hC B hB).2.1 (hC A hA).2.2.1 (hC B hB).2.2.1 hrem
          hX hY (by rw [← hPsz A hA]; exact hXε) (by rw [← hPsz B hB]; exact hYε) hgt
          (fun a ha => (hC A hA).2.2.2 a ha _ hXmem) (fun b hb => (hC B hB).2.2.2 b hb _ hYmem)
        linarith
    · linarith
  -- Sum over all pairs in P × P
  unfold energy2
  rw [hPcard, hP'_card]
  push_cast
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hq'pos : (0 : ℝ) < q' := by exact_mod_cast hq'_pos
  have hbi_sum : ∑ a ∈ P.biUnion C, ∑ b ∈ P.biUnion C,
      (if a ≠ b then sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2 else 0) =
      ∑ A ∈ P, ∑ B ∈ P, ∑ a ∈ C A, ∑ b ∈ C B,
        (if a ≠ b then sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2 else 0) := by
    rw [Finset.sum_biUnion hC_pdisj]
    refine Finset.sum_congr rfl fun A _ => ?_
    calc ∑ a ∈ C A, ∑ b ∈ P.biUnion C, (if a ≠ b then sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2 else 0)
        = ∑ a ∈ C A, ∑ B ∈ P, ∑ b ∈ C B, (if a ≠ b then sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2 else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_biUnion hC_pdisj
      _ = _ := Finset.sum_comm
  rw [hbi_sum]
  have hsum_lb : ∑ A ∈ P, ∑ B ∈ P,
      (if A ≠ B then sDens G₁ p A B ^ 2 + sDens G₂ p A B ^ 2 +
        (if (A, B) ∈ Irr then ε ^ 4 / 16 else 0) - 16 * D ^ 2 * η else 0) ≤
      (∑ A ∈ P, ∑ B ∈ P, ∑ a ∈ C A, ∑ b ∈ C B,
        (if a ≠ b then sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2 else 0)) / ((q' : ℝ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun A hA => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun B hB => ?_
    by_cases hAB : A ≠ B
    · rw [if_pos hAB]
      have hne_ab : ∀ a ∈ C A, ∀ b ∈ C B, a ≠ b := by
        intro a ha b hb heq
        subst heq
        have hdisj := hPdisj hA hB hAB
        have hsz := ((hC A hA).2.1 a ha).2
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #a)
        exact Finset.disjoint_left.mp hdisj (((hC A hA).2.1 a ha).1 hv) (((hC B hB).2.1 a hb).1 hv)
      have heq_sum : (∑ a ∈ C A, ∑ b ∈ C B, if a ≠ b then sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2 else 0) =
          ∑ a ∈ C A, ∑ b ∈ C B, (sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => if_pos (hne_ab a ha b hb)
      rw [heq_sum]
      exact hpair_lb A hA B hB hAB
    · rw [if_neg hAB]
      apply div_nonneg _ (sq_nonneg _)
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
      split_ifs <;> positivity
  have hsplit_lhs : ∑ A ∈ P, ∑ B ∈ P,
      (if A ≠ B then sDens G₁ p A B ^ 2 + sDens G₂ p A B ^ 2 +
        (if (A, B) ∈ Irr then ε ^ 4 / 16 else 0) - 16 * D ^ 2 * η else 0) =
      (∑ A ∈ P, ∑ B ∈ P, if A ≠ B then sDens G₁ p A B ^ 2 + sDens G₂ p A B ^ 2 else 0) +
      (#Irr : ℝ) * (ε ^ 4 / 16) -
      (∑ A ∈ P, ∑ B ∈ P, if A ≠ B then 16 * D ^ 2 * η else 0) := by
    have h1 : ∀ A B, (if A ≠ B then sDens G₁ p A B ^ 2 + sDens G₂ p A B ^ 2 +
        (if (A, B) ∈ Irr then ε ^ 4 / 16 else 0) - 16 * D ^ 2 * η else 0) =
        (if A ≠ B then sDens G₁ p A B ^ 2 + sDens G₂ p A B ^ 2 else 0) +
        (if (A, B) ∈ Irr then ε ^ 4 / 16 else 0) -
        (if A ≠ B then 16 * D ^ 2 * η else 0) := by
      intro A B
      by_cases hAB : A ≠ B <;> by_cases hmem : (A, B) ∈ Irr
      · simp [hAB, hmem]
      · simp [hAB, hmem]
      · exfalso; exact hAB (Finset.mem_filter.mp hmem).2.1
      · simp [hAB, hmem]
    have hsum1 : ∑ A ∈ P, ∑ B ∈ P, (if A ≠ B then sDens G₁ p A B ^ 2 + sDens G₂ p A B ^ 2 +
        (if (A, B) ∈ Irr then ε ^ 4 / 16 else 0) - 16 * D ^ 2 * η else 0) =
        (∑ A ∈ P, ∑ B ∈ P, if A ≠ B then sDens G₁ p A B ^ 2 + sDens G₂ p A B ^ 2 else 0) +
        (∑ A ∈ P, ∑ B ∈ P, if (A, B) ∈ Irr then ε ^ 4 / 16 else 0) -
        (∑ A ∈ P, ∑ B ∈ P, if A ≠ B then 16 * D ^ 2 * η else 0) := by
      calc ∑ A ∈ P, ∑ B ∈ P, _ = ∑ A ∈ P, ∑ B ∈ P,
            ((if A ≠ B then sDens G₁ p A B ^ 2 + sDens G₂ p A B ^ 2 else 0) +
             (if (A, B) ∈ Irr then ε ^ 4 / 16 else 0) -
             (if A ≠ B then 16 * D ^ 2 * η else 0)) :=
            Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => h1 A B
        _ = _ := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsum1]
    congr 1; congr 1
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (P ×ˢ P).filter (· ∈ Irr) = Irr := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    rw [hfilt]
  have hloss_le : ∑ A ∈ P, ∑ B ∈ P, (if A ≠ B then 16 * D ^ 2 * η else 0) ≤
      (m : ℝ) ^ 2 * (16 * D ^ 2 * η) := by
    calc ∑ A ∈ P, ∑ B ∈ P, (if A ≠ B then 16 * D ^ 2 * η else 0)
        ≤ ∑ _A ∈ P, ∑ _B ∈ P, (16 * D ^ 2 * η) := by
          refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
          split_ifs
          · exact le_rfl
          · positivity
      _ = (m : ℝ) ^ 2 * (16 * D ^ 2 * η) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hPcard]; ring
  have hdiv_m2 : ((∑ A ∈ P, ∑ B ∈ P, ∑ a ∈ C A, ∑ b ∈ C B,
      if a ≠ b then sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2 else 0) / ((q' : ℝ) ^ 2)) / ((m : ℝ) ^ 2) =
      (∑ A ∈ P, ∑ B ∈ P, ∑ a ∈ C A, ∑ b ∈ C B,
      if a ≠ b then sDens G₁ p a b ^ 2 + sDens G₂ p a b ^ 2 else 0) / (((m : ℝ) * (q' : ℝ)) ^ 2) := by
    rw [div_div, mul_comm ((q' : ℝ) ^ 2), ← mul_pow]
  rw [← hdiv_m2]
  have hm2pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hfinal := div_le_div_of_nonneg_right hsum_lb hm2pos.le
  rw [hsplit_lhs, sub_div, add_div] at hfinal
  have hgain_irr : ε ^ 5 / 16 ≤ (#Irr : ℝ) * (ε ^ 4 / 16) / (m : ℝ) ^ 2 := by
    rw [le_div_iff₀ hm2pos]
    have hirr' : ε * (m : ℝ) ^ 2 ≤ (#Irr : ℝ) := le_of_lt hirr
    have h1 := mul_le_mul_of_nonneg_right hirr' (div_nonneg (pow_nonneg hε0.le 4) (by norm_num : (0 : ℝ) ≤ 16))
    linarith
  have hloss_div : (∑ A ∈ P, ∑ B ∈ P, if A ≠ B then 16 * D ^ 2 * η else 0) / (m : ℝ) ^ 2 ≤
      16 * D ^ 2 * η := by
    rw [div_le_iff₀ hm2pos]; linarith
  have h16η : 16 * D ^ 2 * η ≤ ε ^ 5 / 32 := by
    have hD2ne : D ^ 2 ≠ 0 := by positivity
    dsimp only [η]
    have heq : 16 * D ^ 2 * (ε ^ 5 / (2000 * D ^ 2)) = (16 / 2000) * ε ^ 5 := by
      field_simp [hD2ne]
    rw [heq]
    have hε5 : 0 ≤ ε ^ 5 := pow_nonneg hε0.le 5
    linarith
  linarith

/-- Recursive bounds for `sparse_regularity_2color`:
    given remaining steps `k`, current part count `m`, and drop parameter `η`,
    returns `(T_max, S_min, div_bound)`. -/
private noncomputable def regBounds (η : ℝ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, m => (m, Nat.ceil (2 / η) + 2, 1)
  | k + 1, m =>
    let q_tot := Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) + 2 ^ (4 * m) + 2
    let q' := q_tot - 2 ^ (4 * m)
    let (T', S', d') := regBounds η k (m * q')
    (T', q_tot * max q_tot S', (2 * q_tot) * d')

private lemma regBounds_props {η : ℝ} :
    ∀ k m, 1 ≤ m →
      m ≤ (regBounds η k m).1 ∧ 1 ≤ (regBounds η k m).2.1 ∧ 1 ≤ (regBounds η k m).2.2 ∧
      Nat.ceil (2 / η) + 2 ≤ (regBounds η k m).2.1 := by
  intro k
  induction k with
  | zero =>
    intro m _
    simp only [regBounds]
    exact ⟨le_rfl, by omega, le_rfl, le_rfl⟩
  | succ k ih =>
    intro m hm
    simp only [regBounds]
    set q_tot := Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) + 2 ^ (4 * m) + 2
    set q' := q_tot - 2 ^ (4 * m)
    have hq'2 : 2 ≤ q' := by dsimp only [q', q_tot]; omega
    have hqtot2 : 2 ≤ q_tot := by
      have : 2 ≤ Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) + 2 ^ (4 * m) + 2 := Nat.le_add_left 2 _
      exact this
    obtain ⟨h1, h2, h3, h4⟩ := ih (m * q') (by nlinarith)
    refine ⟨le_trans (Nat.le_mul_of_pos_right m (by omega)) h1, ?_, ?_, ?_⟩
    · have : 1 ≤ max q_tot (regBounds η k (m * q')).2.1 := le_trans h2 (le_max_right _ _)
      nlinarith
    · nlinarith
    · have : Nat.ceil (2 / η) + 2 ≤ max q_tot (regBounds η k (m * q')).2.1 :=
        le_trans h4 (le_max_right _ _)
      exact le_trans this (Nat.le_mul_of_pos_left _ (by omega))

private lemma sparse_reg_loop {β : Type*} [DecidableEq β]
    (G₁ G₂ : SimpleGraph β) {ε D p : ℝ} {m₀ K d_max s₀ : ℕ}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hD : 1 ≤ D) (hp : 0 < p) (hm₀ : 1 ≤ m₀) (hd_ge1 : 1 ≤ d_max)
    (hK_gt : 2 * D ^ 2 < (K : ℝ) * (ε ^ 5 / 32))
    (hK_drop : (K : ℝ) * (ε ^ 5 / (2000 * D ^ 2)) ≤ 1 / 20)
    (P₀ : Finset (Finset β))
    (hup : ∀ U W : Finset β, (ε ^ 5 / (2000 * D ^ 2) / (d_max : ℝ)) * s₀ ≤ #U →
      (ε ^ 5 / (2000 * D ^ 2) / (d_max : ℝ)) * s₀ ≤ #W → sDens G₁ p U W ≤ D ∧ sDens G₂ p U W ≤ D) :
    let η : ℝ := ε ^ 5 / (2000 * D ^ 2)
    ∀ (k : ℕ), k ≤ K →
      ∀ (r s : ℕ) (sub : Finset β → Finset (Finset β)),
        1 ≤ r →
        (regBounds η k (m₀ * r)).2.1 ≤ s →
        (s₀ : ℝ) ≤ (d_max / (regBounds η k (m₀ * r)).2.2 : ℝ) * s →
        (1 - ((K - k : ℕ) : ℝ) * η) * s₀ ≤ (r : ℝ) * (s : ℝ) →
        (K - k : ℕ) * (ε ^ 5 / 32) ≤ energy2 G₁ G₂ p (P₀.biUnion sub) →
        (∀ B ∈ P₀, #(sub B) = r ∧ (∀ c ∈ sub B, c ⊆ B ∧ #c = s) ∧
          (sub B : Set (Finset β)).PairwiseDisjoint id) →
        #(P₀.biUnion sub) = m₀ * r →
        ((P₀.biUnion sub : Finset (Finset β)) : Set (Finset β)).PairwiseDisjoint id →
        ∃ (r' s' : ℕ) (sub' : Finset β → Finset (Finset β)),
          1 ≤ r' ∧ 1 ≤ s' ∧ m₀ * r' ≤ (regBounds η k (m₀ * r)).1 ∧
          (19 / 20 : ℝ) * s₀ ≤ (r' : ℝ) * (s' : ℝ) ∧
          (∀ B ∈ P₀, #(sub' B) = r' ∧ (∀ c ∈ sub' B, c ⊆ B ∧ #c = s') ∧
            (sub' B : Set (Finset β)).PairwiseDisjoint id) ∧
          #(P₀.biUnion sub') = m₀ * r' ∧
          ((P₀.biUnion sub' : Finset (Finset β)) : Set (Finset β)).PairwiseDisjoint id ∧
          (open scoped Classical in
            (#(((P₀.biUnion sub') ×ˢ (P₀.biUnion sub')).filter
              fun e => e.1 ≠ e.2 ∧ ¬ (isSparseReg G₁ p ε e.1 e.2 ∧ isSparseReg G₂ p ε e.1 e.2)) : ℝ) ≤
            ε * (#(P₀.biUnion sub') : ℝ) ^ 2) := by
  classical
  set η : ℝ := ε ^ 5 / (2000 * D ^ 2)
  set β_reg : ℝ := η / (d_max : ℝ)
  have hη0 : 0 < η := by positivity
  have hη4 : η ≤ 1 / 4 := by
    have h1 : ε ^ 5 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    have h2 : 4 ≤ 2000 * D ^ 2 := by nlinarith
    exact div_le_div₀ zero_le_one h1 (by norm_num) h2
  have hβ0 : 0 < β_reg := by positivity
  dsimp only
  intro k
  induction k with
  | zero =>
    intro _ r s sub hr hs_ge hs_div _ henergy hsub hPcard hPdisj
    exfalso
    have hPmin : ∀ A ∈ P₀.biUnion sub, β_reg * s₀ ≤ #A := by
      intro A hA
      obtain ⟨B, hB, hAB⟩ := Finset.mem_biUnion.mp hA
      rw [(hsub B hB).2.1 A hAB |>.2]
      simp only [regBounds, Nat.cast_one, div_one] at hs_div
      have h1 : β_reg * s₀ ≤ β_reg * ((d_max : ℝ) * s) := mul_le_mul_of_nonneg_left hs_div hβ0.le
      have h2 : β_reg * ((d_max : ℝ) * s) = η * s := by
        dsimp only [β_reg]; have hdne : (d_max : ℝ) ≠ 0 := by positivity
        field_simp [hdne]
      have h3 : η * s ≤ s := by
        calc η * s ≤ 1 * s := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          _ = s := one_mul _
      linarith
    have hle := energy2_le G₁ G₂ hp (fun U W hU hW => (hup U W hU hW).1)
      (fun U W hU hW => (hup U W hU hW).2) hPmin
    simp only [Nat.sub_zero] at henergy
    linarith
  | succ k ih =>
    intro hk r s sub hr hs_ge hs_div hcov henergy hsub hPcard hPdisj
    set P := P₀.biUnion sub
    set m := m₀ * r
    have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
    have hPsz : ∀ A ∈ P, #A = s := by
      intro A hA
      obtain ⟨B, hB, hAB⟩ := Finset.mem_biUnion.mp hA
      exact ((hsub B hB).2.1 A hAB).2
    have hs_pos : 1 ≤ s := le_trans (regBounds_props (k + 1) m hm1).2.1 hs_ge
    by_cases hgood : (#((P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧ ¬ (isSparseReg G₁ p ε e.1 e.2 ∧ isSparseReg G₂ p ε e.1 e.2)) : ℝ) ≤
        ε * (#P : ℝ) ^ 2
    · have hKsub_le : ((K - (k + 1) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K (k + 1)
      have hcov19 : (19 / 20 : ℝ) * s₀ ≤ (r : ℝ) * (s : ℝ) := by
        have h1 : (19 / 20 : ℝ) ≤ 1 - ((K - (k + 1) : ℕ) : ℝ) * η := by
          have : ((K - (k + 1) : ℕ) : ℝ) * η ≤ (K : ℝ) * η := mul_le_mul_of_nonneg_right hKsub_le hη0.le
          linarith
        exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hcov
      exact ⟨r, s, sub, hr, hs_pos, (regBounds_props (k + 1) m hm1).1, hcov19, hsub, hPcard, hPdisj, hgood⟩
    · have hirr : ε * (m : ℝ) ^ 2 < (#((P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧ ¬ (isSparseReg G₁ p ε e.1 e.2 ∧ isSparseReg G₂ p ε e.1 e.2)) : ℝ) := by
        rw [hPcard] at hgood; exact lt_of_not_ge hgood
      set q_tot := Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) + 2 ^ (4 * m) + 2
      set q' := q_tot - 2 ^ (4 * m)
      set s' := s / q_tot
      have hqtot2 : 2 ≤ q_tot := by
        have : 2 ≤ Nat.ceil (((2 ^ (4 * m) : ℝ) + 1) / η) + 2 ^ (4 * m) + 2 := Nat.le_add_left 2 _
        exact this
      have hq'2 : 2 ≤ q' := by dsimp only [q', q_tot]; omega
      have hs_unfold : q_tot * max q_tot (regBounds η k (m * q')).2.1 ≤ s := by
        simpa only [regBounds] using hs_ge
      have hq_le_s' : q_tot ≤ s' := by
        have h1 : q_tot * q_tot ≤ s := le_trans (Nat.mul_le_mul_left q_tot (le_max_left _ _)) hs_unfold
        exact (Nat.le_div_iff_mul_le (by omega : 0 < q_tot)).mpr h1
      have hs'_ge_min : (regBounds η k (m * q')).2.1 ≤ s' := by
        have h1 : q_tot * (regBounds η k (m * q')).2.1 ≤ s :=
          le_trans (Nat.mul_le_mul_left q_tot (le_max_right _ _)) hs_unfold
        exact (Nat.le_div_iff_mul_le (by omega : 0 < q_tot)).mpr (by rw [mul_comm]; exact h1)
      have hη_big : 1 / η ≤ (s : ℝ) := by
        have h1 : Nat.ceil (2 / η) + 2 ≤ s := le_trans (regBounds_props (k + 1) m hm1).2.2.2 hs_ge
        have h2 : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (2 / η) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 / η) ≤ s)
        have h4 : 1 / η ≤ 2 / η := div_le_div_of_nonneg_right (by norm_num) hη0.le
        exact h4.trans (h2.trans h3)
      have hη_min : β_reg * s₀ ≤ η * s := by
        have hd_ge : (1 : ℝ) ≤ ((regBounds η (k + 1) m).2.2 : ℝ) := by
          exact_mod_cast (regBounds_props (k + 1) m hm1).2.2.1
        have hdiv_le : (d_max : ℝ) / ((regBounds η (k + 1) m).2.2 : ℝ) ≤ (d_max : ℝ) :=
          div_le_self (Nat.cast_nonneg _) hd_ge
        have hs₀_le : (s₀ : ℝ) ≤ (d_max : ℝ) * s := hs_div.trans (mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _))
        have h1 := mul_le_mul_of_nonneg_left hs₀_le hβ0.le
        have h2 : β_reg * ((d_max : ℝ) * s) = η * s := by
          dsimp only [β_reg]; have hdne : (d_max : ℝ) ≠ 0 := by positivity
          field_simp [hdne]
        linarith
      obtain ⟨C, hC, hrem', hP'card, hP'disj, henergy'⟩ :=
        sparse_reg_step G₁ G₂ hp hD hε0 hε4 (fun U W hU hW => (hup U W hU hW).1)
          (fun U W hU hW => (hup U W hU hW).2) hm1 hPcard hPsz hPdisj hη_big hη_min hq_le_s' hirr
      obtain ⟨sub', hsub'_def⟩ : ∃ f : Finset β → Finset (Finset β), f = fun B => (sub B).biUnion C := ⟨_, rfl⟩
      have hs'pos : 0 < s' := lt_of_lt_of_le (by omega : 0 < q_tot) hq_le_s'
      have hC_pdisj : (P : Set (Finset β)).PairwiseDisjoint C := by
        intro A hA B hB hne
        change Disjoint (C A) (C B)
        rw [Finset.disjoint_left]
        intro c hcA hcB
        have hsz : #c = s' := ((hC A hA).2.1 c hcA).2
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (hsz ▸ hs'pos)
        exact Finset.disjoint_left.mp (hPdisj hA hB hne) (((hC A hA).2.1 c hcA).1 hv) (((hC B hB).2.1 c hcB).1 hv)
      have hP'_eq : P₀.biUnion sub' = P.biUnion C := by
        rw [hsub'_def]
        ext c
        simp only [Finset.mem_biUnion, P]
        constructor
        · rintro ⟨B, hB, A, hA, hc⟩; exact ⟨A, ⟨B, hB, hA⟩, hc⟩
        · rintro ⟨A, ⟨B, hB, hA⟩, hc⟩; exact ⟨B, hB, A, hA, hc⟩
      have hsub' : ∀ B ∈ P₀, #(sub' B) = r * q' ∧ (∀ c ∈ sub' B, c ⊆ B ∧ #c = s') ∧
          (sub' B : Set (Finset β)).PairwiseDisjoint id := by
        intro B hB
        have hsubB_sub_P : sub B ⊆ P := fun A hA => Finset.mem_biUnion.mpr ⟨B, hB, hA⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hsub'_def, Finset.card_biUnion (hC_pdisj.subset hsubB_sub_P)]
          calc ∑ A ∈ sub B, #(C A) = ∑ _A ∈ sub B, q' :=
                Finset.sum_congr rfl fun A hA => (hC A (hsubB_sub_P hA)).1
            _ = r * q' := by rw [Finset.sum_const, smul_eq_mul, (hsub B hB).1]
        · intro c hc
          rw [hsub'_def] at hc
          obtain ⟨A, hA, hcA⟩ := Finset.mem_biUnion.mp hc
          have h1 := (hC A (hsubB_sub_P hA)).2.1 c hcA
          exact ⟨h1.1.trans ((hsub B hB).2.1 A hA).1, h1.2⟩
        · exact hP'disj.subset fun c hc => hP'_eq ▸ Finset.mem_biUnion.mpr ⟨B, hB, hc⟩
      have hs'_div : (s₀ : ℝ) ≤ (d_max / (regBounds η k (m₀ * (r * q'))).2.2 : ℝ) * s' := by
        have hm_eq : m₀ * (r * q') = m * q' := by dsimp only [m]; ring
        rw [hm_eq]
        have hd_nat : (regBounds η (k + 1) m).2.2 = 2 * q_tot * (regBounds η k (m * q')).2.2 := rfl
        have hd_unfold : ((regBounds η (k + 1) m).2.2 : ℝ) =
            (2 * (q_tot : ℝ)) * ((regBounds η k (m * q')).2.2 : ℝ) := by
          rw [hd_nat]; push_cast; rfl
        have hs_le_2qs' : (s : ℝ) ≤ 2 * (q_tot : ℝ) * (s' : ℝ) := by
          have hdiv := Nat.div_add_mod s q_tot
          have hmod : s % q_tot < q_tot := Nat.mod_lt s (by omega)
          have : s ≤ q_tot * s' + q_tot * s' := by
            have : s % q_tot ≤ q_tot * s' := le_trans (le_of_lt hmod) (Nat.le_mul_of_pos_right _ hs'pos)
            dsimp only [s'] at *; omega
          have : (s : ℝ) ≤ ((q_tot * s' + q_tot * s' : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
        have hd'_pos : (0 : ℝ) < ((regBounds η k (m * q')).2.2 : ℝ) := by
          exact_mod_cast (regBounds_props k (m * q') (by nlinarith)).2.2.1
        have hqtot_pos : (0 : ℝ) < (q_tot : ℝ) := by exact_mod_cast (by omega : 0 < q_tot)
        have hden_pos : (0 : ℝ) < ((regBounds η (k + 1) m).2.2 : ℝ) := by
          rw [hd_unfold]; exact mul_pos (mul_pos two_pos hqtot_pos) hd'_pos
        calc (s₀ : ℝ) ≤ (d_max / ((regBounds η (k + 1) m).2.2 : ℝ)) * s := hs_div
          _ ≤ (d_max / ((regBounds η (k + 1) m).2.2 : ℝ)) * (2 * (q_tot : ℝ) * (s' : ℝ)) :=
              mul_le_mul_of_nonneg_left hs_le_2qs' (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
          _ = (d_max / ((regBounds η k (m * q')).2.2 : ℝ)) * s' := by
              rw [hd_unfold]; field_simp [hd'_pos.ne', hqtot_pos.ne']
      have hcov' : (1 - ((K - k : ℕ) : ℝ) * η) * s₀ ≤ ((r * q' : ℕ) : ℝ) * (s' : ℝ) := by
        have hKsub : ((K - k : ℕ) : ℝ) = ((K - (k + 1) : ℕ) : ℝ) + 1 := by
          have : K - k = (K - (k + 1)) + 1 := by omega
          exact_mod_cast this
        have h1 : 1 - ((K - k : ℕ) : ℝ) * η ≤ (1 - η) * (1 - ((K - (k + 1) : ℕ) : ℝ) * η) := by
          rw [hKsub]
          have hnn : 0 ≤ ((K - (k + 1) : ℕ) : ℝ) * η ^ 2 :=
            mul_nonneg (Nat.cast_nonneg _) (sq_nonneg η)
          have hexp2 : (1 - η) * (1 - ((K - (k + 1) : ℕ) : ℝ) * η) -
              (1 - (((K - (k + 1) : ℕ) : ℝ) + 1) * η) =
              ((K - (k + 1) : ℕ) : ℝ) * η ^ 2 := by ring
          linarith only [hnn, hexp2]
        have h2 : (1 - η) * ((r : ℝ) * (s : ℝ)) ≤ ((r * q' : ℕ) : ℝ) * (s' : ℝ) := by
          push_cast
          calc (1 - η) * ((r : ℝ) * (s : ℝ)) = (r : ℝ) * ((1 - η) * s) := by ring
            _ ≤ (r : ℝ) * ((q' : ℝ) * (s' : ℝ)) := mul_le_mul_of_nonneg_left hrem' (Nat.cast_nonneg _)
            _ = (r : ℝ) * (q' : ℝ) * (s' : ℝ) := by ring
        have h1mη : 0 ≤ 1 - η := by linarith only [hη4]
        calc (1 - ((K - k : ℕ) : ℝ) * η) * s₀
            ≤ (1 - η) * (1 - ((K - (k + 1) : ℕ) : ℝ) * η) * s₀ :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          _ = (1 - η) * ((1 - ((K - (k + 1) : ℕ) : ℝ) * η) * s₀) := by ring
          _ ≤ (1 - η) * ((r : ℝ) * (s : ℝ)) := mul_le_mul_of_nonneg_left hcov h1mη
          _ ≤ ((r * q' : ℕ) : ℝ) * (s' : ℝ) := h2
      have henergy_new : ((K - k : ℕ) : ℝ) * (ε ^ 5 / 32) ≤ energy2 G₁ G₂ p (P₀.biUnion sub') := by
        rw [hP'_eq]
        have hKsub : ((K - k : ℕ) : ℝ) = ((K - (k + 1) : ℕ) : ℝ) + 1 := by
          have : K - k = (K - (k + 1)) + 1 := by omega
          exact_mod_cast this
        rw [hKsub]
        linarith only [henergy, henergy']
      have hm_eq : m₀ * (r * q') = m * q' := by dsimp only [m]; ring
      have hP'card' : #(P₀.biUnion sub') = m₀ * (r * q') := by rw [hP'_eq, hP'card, hm_eq]
      have hP'disj' : ((P₀.biUnion sub' : Finset (Finset β)) : Set (Finset β)).PairwiseDisjoint id :=
        hP'_eq ▸ hP'disj
      have hrq'1 : 1 ≤ r * q' := Nat.mul_pos hr (by omega)
      obtain ⟨r', s'', sub'', hr', hs'', hT', hcov'', hsub'', hcard'', hdisj'', hgood''⟩ :=
        ih (by omega) (r * q') s' sub' hrq'1 (hm_eq ▸ hs'_ge_min) hs'_div hcov'
          henergy_new hsub' hP'card' hP'disj'
      have hT_eq : (regBounds η (k + 1) m).1 = (regBounds η k (m * q')).1 := rfl
      exact ⟨r', s'', sub'', hr', hs'', by rw [hT_eq, ← hm_eq]; exact hT',
        hcov'', hsub'', hcard'', hdisj'', hgood''⟩

/-- Kohayakawa–Rödl 2-color Sparse Regularity Lemma (refining any equal-sized initial partition `P₀`). -/
private lemma sparse_regularity_2color (ε D : ℝ) (m₀ : ℕ)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hD : 1 ≤ D) (hm₀ : 1 ≤ m₀) :
    ∃ (T_max S_min : ℕ) (β_reg : ℝ),
      m₀ ≤ T_max ∧ 1 ≤ S_min ∧ 0 < β_reg ∧ β_reg ≤ 1 ∧
      ∀ {β : Type*} [DecidableEq β] (G₁ G₂ : SimpleGraph β) (p : ℝ), 0 < p →
        ∀ (P₀ : Finset (Finset β)) (s₀ : ℕ), S_min ≤ s₀ →
          #P₀ = m₀ → (∀ B ∈ P₀, #B = s₀) → (P₀ : Set (Finset β)).PairwiseDisjoint id →
          (∀ U W : Finset β, β_reg * s₀ ≤ #U → β_reg * s₀ ≤ #W → sDens G₁ p U W ≤ D ∧ sDens G₂ p U W ≤ D) →
          ∃ (r s : ℕ) (sub : Finset β → Finset (Finset β)),
            1 ≤ r ∧ 1 ≤ s ∧ m₀ * r ≤ T_max ∧
            (19 / 20 : ℝ) * s₀ ≤ (r : ℝ) * (s : ℝ) ∧
            (∀ B ∈ P₀, #(sub B) = r ∧ (∀ c ∈ sub B, c ⊆ B ∧ #c = s) ∧
              (sub B : Set (Finset β)).PairwiseDisjoint id) ∧
            #(P₀.biUnion sub) = m₀ * r ∧
            ((P₀.biUnion sub : Finset (Finset β)) : Set (Finset β)).PairwiseDisjoint id ∧
            (open scoped Classical in
              (#(((P₀.biUnion sub) ×ˢ (P₀.biUnion sub)).filter
                fun e => e.1 ≠ e.2 ∧ ¬ (isSparseReg G₁ p ε e.1 e.2 ∧ isSparseReg G₂ p ε e.1 e.2)) : ℝ) ≤
              ε * (#(P₀.biUnion sub) : ℝ) ^ 2) := by
  classical
  set η : ℝ := ε ^ 5 / (2000 * D ^ 2)
  have hη0 : 0 < η := by positivity
  have hη4 : η ≤ 1 / 4 := by
    have h1 : ε ^ 5 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    have h2 : 4 ≤ 2000 * D ^ 2 := by nlinarith
    exact div_le_div₀ zero_le_one h1 (by norm_num) h2
  set K : ℕ := Nat.ceil (64 * D ^ 2 / ε ^ 5) + 1
  have hK_gt : 2 * D ^ 2 < (K : ℝ) * (ε ^ 5 / 32) := by
    have h1 : 64 * D ^ 2 / ε ^ 5 ≤ (Nat.ceil (64 * D ^ 2 / ε ^ 5) : ℝ) := Nat.le_ceil _
    have h2 : 64 * D ^ 2 / ε ^ 5 + 1 ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith
    have h3 : (64 * D ^ 2 / ε ^ 5 + 1) * (ε ^ 5 / 32) = 2 * D ^ 2 + ε ^ 5 / 32 := by
      have hε5ne : ε ^ 5 ≠ 0 := by positivity
      field_simp [hε5ne]; ring
    have h4 : (64 * D ^ 2 / ε ^ 5 + 1) * (ε ^ 5 / 32) ≤ (K : ℝ) * (ε ^ 5 / 32) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h5 : 0 < ε ^ 5 / 32 := by positivity
    linarith
  have hK_drop : (K : ℝ) * η ≤ 1 / 20 := by
    have h1 : (Nat.ceil (64 * D ^ 2 / ε ^ 5) : ℝ) < 64 * D ^ 2 / ε ^ 5 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (K : ℝ) < 64 * D ^ 2 / ε ^ 5 + 2 := by dsimp only [K]; push_cast; linarith
    have h3 : (64 * D ^ 2 / ε ^ 5 + 2) * η = 64 / 2000 + 2 * (ε ^ 5 / (2000 * D ^ 2)) := by
      dsimp only [η]
      have hε5ne : ε ^ 5 ≠ 0 := by positivity
      have hD2ne : D ^ 2 ≠ 0 := by positivity
      field_simp [hε5ne, hD2ne]
    have h4 : ε ^ 5 / (2000 * D ^ 2) ≤ 1 / 2000 := by
      have hε1 : ε ^ 5 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
      have hD1 : (2000 : ℝ) ≤ 2000 * D ^ 2 := by nlinarith
      exact div_le_div₀ zero_le_one hε1 (by norm_num) hD1
    have h5 : (K : ℝ) * η ≤ (64 * D ^ 2 / ε ^ 5 + 2) * η := mul_le_mul_of_nonneg_right h2.le hη0.le
    linarith
  obtain ⟨hT_ge, hS_ge1, hd_ge1, _⟩ := regBounds_props K m₀ hm₀
  set T_max := (regBounds η K m₀).1
  set S_min := (regBounds η K m₀).2.1
  set d_max := (regBounds η K m₀).2.2
  set β_reg : ℝ := η / (d_max : ℝ)
  have hβ0 : 0 < β_reg := by positivity
  have hβ1 : β_reg ≤ 1 := by
    have hd1 : (1 : ℝ) ≤ d_max := by exact_mod_cast hd_ge1
    calc β_reg = η / d_max := rfl
      _ ≤ η / 1 := div_le_div_of_nonneg_left hη0.le zero_lt_one hd1
      _ = η := div_one _
      _ ≤ 1 := by linarith
  refine ⟨T_max, S_min, β_reg, hT_ge, hS_ge1, hβ0, hβ1, ?_⟩
  intro β _ G₁ G₂ p hp P₀ s₀ hs₀ hP₀card hP₀sz hP₀disj hup
  have hsub₀ : ∀ B ∈ P₀, #({B} : Finset (Finset β)) = 1 ∧
      (∀ c ∈ ({B} : Finset (Finset β)), c ⊆ B ∧ #c = s₀) ∧
      (({B} : Finset (Finset β)) : Set (Finset β)).PairwiseDisjoint id := by
    intro B hB
    refine ⟨Finset.card_singleton B, fun c hc => ?_, by simp⟩
    rw [Finset.mem_singleton.mp hc]; exact ⟨Finset.Subset.rfl, hP₀sz B hB⟩
  have hbi₀ : P₀.biUnion (fun B => ({B} : Finset (Finset β))) = P₀ := by ext A; simp
  have hs₀_div : (s₀ : ℝ) ≤ (d_max / (regBounds η K (m₀ * 1)).2.2 : ℝ) * s₀ := by
    rw [mul_one]
    have hdne : (d_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hdne, one_mul]
  have hcov₀ : (1 - ((K - K : ℕ) : ℝ) * η) * s₀ ≤ ((1 : ℕ) : ℝ) * (s₀ : ℝ) := by
    rw [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one]
  have hen₀ : ((K - K : ℕ) : ℝ) * (ε ^ 5 / 32) ≤ energy2 G₁ G₂ p (P₀.biUnion fun B => {B}) := by
    rw [Nat.sub_self, Nat.cast_zero, zero_mul]
    exact energy2_nonneg G₁ G₂ p _
  have hres := sparse_reg_loop G₁ G₂ hε0 hε4 hD hp hm₀ hd_ge1 hK_gt hK_drop P₀ hup
    K le_rfl 1 s₀ (fun B => {B}) le_rfl (by rw [mul_one]; exact hs₀) hs₀_div
    hcov₀ hen₀ hsub₀ (by rw [hbi₀, mul_one, hP₀card]) (by rw [hbi₀]; exact hP₀disj)
  rw [mul_one] at hres
  exact hres

end SparseReg

end Helpers

section Assembly

open scoped Classical

private lemma exists_nat_le_rpow (C γ : ℝ) (hγ : 0 < γ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → C ≤ (N : ℝ) ^ γ := by
  have ht : Filter.Tendsto (fun x : ℝ => x ^ γ) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hγ
  have hev := ht.eventually (Filter.eventually_ge_atTop C)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  refine ⟨Nat.ceil (max X 0), fun N hN => hX (N : ℝ) ?_⟩
  have h1 : max X 0 ≤ (Nat.ceil (max X 0) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (max X 0) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact le_trans (le_max_left X 0) (le_trans h1 h2)

private lemma eCount_eq_sum_deg {α : Type*} [DecidableEq α] (G : SimpleGraph α) (A B : Finset α) :
    open scoped Classical in
    eCount G A B = ∑ u ∈ A, ((B.filter (G.Adj u)).card : ℝ) := by
  classical
  unfold eCount
  have hnat : #((A ×ˢ B).filter fun x => G.Adj x.1 x.2) = ∑ u ∈ A, #(B.filter (G.Adj u)) := by
    calc #((A ×ˢ B).filter fun x => G.Adj x.1 x.2)
        = #(A.biUnion fun u => (B.filter (G.Adj u)).map ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
          congr 1
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
          constructor
          · rintro ⟨⟨hu, hv⟩, hadj⟩
            exact ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩
          · rintro ⟨u', hu', v', ⟨hv', hadj⟩, hEq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            exact ⟨⟨hu', hv'⟩, hadj⟩
      _ = ∑ u ∈ A, #((B.filter (G.Adj u)).map ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
          rw [Finset.card_biUnion]
          intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          simp only [Finset.mem_map] at he₁ he₂
          obtain ⟨_, _, rfl⟩ := he₁
          obtain ⟨_, _, hEq⟩ := he₂
          exact hne (Prod.mk.inj hEq).1.symm
      _ = ∑ u ∈ A, #(B.filter (G.Adj u)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.card_map _
  exact_mod_cast hnat

private lemma eCount_univ_eq_two_mul_edgeSet_ncard {m : ℕ} (G : SimpleGraph (Fin m)) :
    eCount G Finset.univ Finset.univ = 2 * (G.edgeSet.ncard : ℝ) := by
  classical
  rw [eCount_eq_sum_deg]
  have hdeg : ∀ v : Fin m, #(Finset.univ.filter (G.Adj v)) = G.degree v := by
    intro v
    rw [SimpleGraph.degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hsum : ∑ v : Fin m, #(Finset.univ.filter (G.Adj v)) = 2 * G.edgeFinset.card := by
    simp_rw [hdeg]
    exact G.sum_degrees_eq_twice_card_edges
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard]
  exact_mod_cast hsum

private lemma eCount_compl_add {α : Type*} [DecidableEq α] {Γ R : SimpleGraph α} (hR : R ≤ Γ)
    (A B : Finset α) :
    eCount R A B + eCount (Γ \ R) A B = eCount Γ A B := by
  classical
  have hnat : #((A ×ˢ B).filter fun x => R.Adj x.1 x.2) +
      #((A ×ˢ B).filter fun x => (Γ \ R).Adj x.1 x.2) =
      #((A ×ˢ B).filter fun x => Γ.Adj x.1 x.2) := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, SimpleGraph.sdiff_adj]
      constructor
      · rintro (⟨h, hr⟩ | ⟨h, hg, _⟩)
        · exact ⟨h, hR hr⟩
        · exact ⟨h, hg⟩
      · rintro ⟨h, hg⟩
        by_cases hr : R.Adj u v
        · exact Or.inl ⟨h, hr⟩
        · exact Or.inr ⟨h, hg, hr⟩
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, SimpleGraph.sdiff_adj] at hx₁ hx₂
      exact hx₂.2.2 hx₁.2
  have hcast : (#((A ×ˢ B).filter fun x => R.Adj x.1 x.2) : ℝ) +
      (#((A ×ˢ B).filter fun x => (Γ \ R).Adj x.1 x.2) : ℝ) =
      (#((A ×ˢ B).filter fun x => Γ.Adj x.1 x.2) : ℝ) := by exact_mod_cast hnat
  unfold eCount
  convert hcast

private lemma sDens_compl_add {α : Type*} [DecidableEq α] {Γ R : SimpleGraph α} (hR : R ≤ Γ)
    (p : ℝ) (A B : Finset α) :
    sDens R p A B + sDens (Γ \ R) p A B = sDens Γ p A B := by
  unfold sDens
  rw [← add_div, eCount_compl_add hR]

private lemma eCount_le_of_le {α : Type*} [DecidableEq α] {F Γ : SimpleGraph α} (hF : F ≤ Γ)
    (A B : Finset α) : eCount F A B ≤ eCount Γ A B := by
  classical
  have hsub : (A ×ˢ B).filter (fun x => F.Adj x.1 x.2) ⊆ (A ×ˢ B).filter (fun x => Γ.Adj x.1 x.2) := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hF hx.2⟩
  have hcast : (#((A ×ˢ B).filter fun x => F.Adj x.1 x.2) : ℝ) ≤
      (#((A ×ˢ B).filter fun x => Γ.Adj x.1 x.2) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  simpa only [eCount] using hcast

private lemma isSparseReg_comm {α : Type*} [DecidableEq α] {G : SimpleGraph α} {p ε : ℝ} {A B : Finset α}
    (h : isSparseReg G p ε A B) : isSparseReg G p ε B A := by
  intro B' hB' A' hA' hBsz hAsz
  rw [sDens_comm G p B' A', sDens_comm G p B A]
  exact h A' hA' B' hB' hAsz hBsz

private lemma upper_unif_pad {N : ℕ} {Γ : SimpleGraph (Fin N)} {p K₀ M : ℝ}
    (hp : 0 < p) (hK₀ : 0 < K₀)
    (hup : ∀ U W : Finset (Fin N), K₀ / p ≤ #U → K₀ / p ≤ #W → sDens Γ p U W ≤ 3 / 2)
    (U X : Finset (Fin N)) (hU : K₀ / p ≤ #U) (hX : (#X : ℝ) ≤ M)
    (hM_ge : K₀ / p + 1 ≤ M) (hM_le : M ≤ (N : ℝ)) :
    eCount Γ U X ≤ (3 / 2) * (#U : ℝ) * M * p := by
  have hU_pos : (0 : ℝ) < #U := lt_of_lt_of_le (div_pos hK₀ hp) hU
  by_cases hXge : K₀ / p ≤ #X
  · have hd := hup U X hU hXge
    unfold sDens at hd
    have hX_pos : (0 : ℝ) < #X := lt_of_lt_of_le (div_pos hK₀ hp) hXge
    have hden : (0 : ℝ) < (#U : ℝ) * (#X : ℝ) * p := by positivity
    have h1 : eCount Γ U X ≤ (3 / 2) * ((#U : ℝ) * (#X : ℝ) * p) := (div_le_iff₀ hden).mp hd
    calc eCount Γ U X ≤ (3 / 2) * (#U : ℝ) * (#X : ℝ) * p := by linarith
      _ ≤ (3 / 2) * (#U : ℝ) * M * p := by
          have h1' : (3 / 2 : ℝ) * (#U : ℝ) * (#X : ℝ) * p = ((3 / 2 : ℝ) * (#U : ℝ) * p) * (#X : ℝ) := by ring
          have h2' : (3 / 2 : ℝ) * (#U : ℝ) * M * p = ((3 / 2 : ℝ) * (#U : ℝ) * p) * M := by ring
          rw [h1', h2']
          exact mul_le_mul_of_nonneg_left hX (by positivity)
  · push Not at hXge
    set k := Nat.ceil (K₀ / p)
    have hk_ge : K₀ / p ≤ (k : ℝ) := Nat.le_ceil _
    have hk_lt : (k : ℝ) < K₀ / p + 1 := Nat.ceil_lt_add_one (div_nonneg hK₀.le hp.le)
    have hk_le_M : (k : ℝ) ≤ M := by linarith
    have hk_le_N : k ≤ N := by exact_mod_cast le_trans hk_le_M hM_le
    have hX_le_k : #X ≤ k := by
      have : (#X : ℝ) ≤ (k : ℝ) := le_trans hXge.le hk_ge
      exact_mod_cast this
    have hrem : k - #X ≤ #(Finset.univ \ X) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hrem
    set X' := X ∪ Y
    have hdisj : Disjoint X Y := Disjoint.mono_right hYsub disjoint_sdiff_self_right
    have hX'card : #X' = k := by
      rw [Finset.card_union_of_disjoint hdisj, hYcard]; omega
    have hX'ge : K₀ / p ≤ (#X' : ℝ) := by rw [hX'card]; exact hk_ge
    have hd := hup U X' hU hX'ge
    unfold sDens at hd
    have hX'_pos : (0 : ℝ) < (#X' : ℝ) := lt_of_lt_of_le (div_pos hK₀ hp) hX'ge
    have hden : (0 : ℝ) < (#U : ℝ) * (#X' : ℝ) * p := by positivity
    have h1 : eCount Γ U X' ≤ (3 / 2) * ((#U : ℝ) * (#X' : ℝ) * p) := (div_le_iff₀ hden).mp hd
    have hmono : eCount Γ U X ≤ eCount Γ U X' := eCount_mono Γ Finset.Subset.rfl Finset.subset_union_left
    have hX'leM : (#X' : ℝ) ≤ M := by rw [hX'card]; exact hk_le_M
    calc eCount Γ U X ≤ eCount Γ U X' := hmono
      _ ≤ ((3 / 2 : ℝ) * (#U : ℝ) * p) * (#X' : ℝ) := by linarith
      _ ≤ ((3 / 2 : ℝ) * (#U : ℝ) * p) * M := mul_le_mul_of_nonneg_left hX'leM (by positivity)
      _ = (3 / 2) * (#U : ℝ) * M * p := by ring

private lemma reg_low_deg_card {α : Type*} [DecidableEq α] (F : SimpleGraph α) {p ε d_min : ℝ}
    (hp : 0 < p) (hε : 0 < ε) {A B B' : Finset α}
    (hreg : isSparseReg F p ε A B) (hB'sub : B' ⊆ B) (hB'sz : ε * #B ≤ #B')
    (hd : d_min ≤ sDens F p A B) (hB_pos : 0 < #B) :
    open scoped Classical in
    (#(A.filter fun u => ((B'.filter (F.Adj u)).card : ℝ) < (d_min - 2 * ε) * (#B' : ℝ) * p) : ℝ) ≤ ε * #A := by
  classical
  set Bad := A.filter fun u => ((B'.filter (F.Adj u)).card : ℝ) < (d_min - 2 * ε) * (#B' : ℝ) * p
  by_contra hlt
  push Not at hlt
  have hB'_pos : (0 : ℝ) < #B' := lt_of_lt_of_le (mul_pos hε (by exact_mod_cast hB_pos)) hB'sz
  have hBad_pos : (0 : ℝ) < #Bad := by
    have : 0 ≤ ε * (#A : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
    linarith
  have hBad_ne : Bad.Nonempty := Finset.card_pos.mp (by exact_mod_cast hBad_pos)
  have hreg' := hreg Bad (Finset.filter_subset _ _) B' hB'sub hlt.le hB'sz
  have hlow : d_min - ε ≤ sDens F p Bad B' := by
    have := (abs_le.mp hreg').1
    linarith
  have hden : (0 : ℝ) < (#Bad : ℝ) * (#B' : ℝ) * p := by positivity
  have he_ge : (d_min - ε) * ((#Bad : ℝ) * (#B' : ℝ) * p) ≤ eCount F Bad B' :=
    (le_div_iff₀ hden).mp hlow
  have he_lt : eCount F Bad B' < (#Bad : ℝ) * ((d_min - 2 * ε) * (#B' : ℝ) * p) := by
    rw [eCount_eq_sum_deg]
    calc ∑ u ∈ Bad, ((B'.filter (F.Adj u)).card : ℝ)
        < ∑ _u ∈ Bad, ((d_min - 2 * ε) * (#B' : ℝ) * p) :=
          Finset.sum_lt_sum_of_nonempty hBad_ne (fun u hu => (Finset.mem_filter.mp hu).2)
      _ = (#Bad : ℝ) * ((d_min - 2 * ε) * (#B' : ℝ) * p) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hgap : (0 : ℝ) < ε * (#Bad : ℝ) * (#B' : ℝ) * p := by positivity
  linarith

private lemma trim_20_clusters {N m₁ : ℕ} (F : SimpleGraph (Fin N)) {p d₀ ε : ℝ}
    (hp : 0 < p) (hd₀ : 0 < d₀) (hε : 0 < ε) (hε_d : ε ≤ d₀ / 100) (hε_small : ε ≤ 1 / 40000)
    (hm₁_big : 100000 ≤ m₁)
    (U : Fin 20 → Finset (Fin N))
    (hUsz : ∀ a, #(U a) = m₁)
    (hUreg : ∀ a b, a ≠ b → isSparseReg F p ε (U a) (U b) ∧ d₀ ≤ sDens F p (U a) (U b))
    (Bad_all : Finset (Fin N)) (hBad : (#Bad_all : ℝ) ≤ (1 / 20 : ℝ) * m₁) :
    ∃ (nt : ℕ) (V : Fin 20 → Finset (Fin N)),
      (9 / 10 : ℝ) * m₁ ≤ nt ∧ nt ≤ m₁ ∧
      (∀ a, V a ⊆ U a ∧ Disjoint (V a) Bad_all ∧ #(V a) = nt) ∧
      (∀ a b, a ≠ b → ∀ u ∈ V a, (d₀ / 2) * (nt : ℝ) * p ≤ ((V b).filter (F.Adj u)).card) := by
  classical
  set t₀ := m₁ - Nat.ceil ((1 / 20 : ℝ) * m₁)
  have ht₀_le : t₀ ≤ m₁ := Nat.sub_le _ _
  have hceil_lt : (Nat.ceil ((1 / 20 : ℝ) * m₁) : ℝ) < (1 / 20 : ℝ) * m₁ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hceil_le_m₁ : Nat.ceil ((1 / 20 : ℝ) * m₁) ≤ m₁ := by
    have hm₁r : (100000 : ℝ) ≤ m₁ := by exact_mod_cast hm₁_big
    have : (Nat.ceil ((1 / 20 : ℝ) * m₁) : ℝ) ≤ m₁ := by linarith
    exact_mod_cast this
  have hBad_le_ceil : #Bad_all ≤ Nat.ceil ((1 / 20 : ℝ) * m₁) := by
    have : (#Bad_all : ℝ) ≤ (Nat.ceil ((1 / 20 : ℝ) * m₁) : ℝ) := le_trans hBad (Nat.le_ceil _)
    exact_mod_cast this
  have hW₀_ex : ∀ a : Fin 20, ∃ W ⊆ U a \ Bad_all, #W = t₀ := by
    intro a
    apply Finset.exists_subset_card_eq
    have h1 : #(U a) - #Bad_all ≤ #(U a \ Bad_all) := Finset.le_card_sdiff Bad_all (U a)
    rw [hUsz a] at h1
    omega
  choose W₀ hW₀_sub hW₀_card using hW₀_ex
  set M_lim := 380 * (Nat.ceil (ε * m₁) + 1)
  have hM_bound : (M_lim : ℝ) ≤ (1 / 40 : ℝ) * m₁ := by
    have h1 : (Nat.ceil (ε * m₁) : ℝ) < ε * m₁ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm₁r : (100000 : ℝ) ≤ m₁ := by exact_mod_cast hm₁_big
    have h2 : (M_lim : ℝ) = 380 * ((Nat.ceil (ε * m₁) : ℝ) + 1) := by
      dsimp only [M_lim]; push_cast; ring
    have h3 : 380 * (ε * m₁) ≤ (380 / 40000 : ℝ) * m₁ := by
      have : 380 * ε ≤ 380 / 40000 := by linarith
      calc 380 * (ε * m₁) = (380 * ε) * m₁ := by ring
        _ ≤ (380 / 40000 : ℝ) * m₁ := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    linarith
  have ht₀_sub_M : (9 / 10 : ℝ) * m₁ ≤ (t₀ : ℝ) - (M_lim : ℝ) := by
    have hm₁r : (100000 : ℝ) ≤ m₁ := by exact_mod_cast hm₁_big
    have ht₀_r : (t₀ : ℝ) = (m₁ : ℝ) - (Nat.ceil ((1 / 20 : ℝ) * m₁) : ℝ) :=
      Nat.cast_sub hceil_le_m₁
    linarith
  have hM_le_t₀ : M_lim + 1 ≤ t₀ := by
    have hm₁r : (100000 : ℝ) ≤ m₁ := by exact_mod_cast hm₁_big
    have : (M_lim : ℝ) + 1 ≤ (t₀ : ℝ) := by linarith
    exact_mod_cast this
  -- Induction on remaining steps `rem` from `M_lim` down to `0`
  have hloop : ∀ (rem : ℕ), rem ≤ M_lim →
      ∀ (W : Fin 20 → Finset (Fin N)) (del : Fin 20 → Fin 20 → Finset (Fin N)),
        (∀ a, W a ⊆ W₀ a ∧ #(W a) = t₀ - (M_lim - rem)) →
        (∀ a b, del a b ⊆ W₀ a ∧ Disjoint (W a) (del a b)) →
        (∀ a, del a a = ∅) →
        (∀ a b, ∀ u ∈ del a b, ((W b).filter (F.Adj u)).card < (d₀ / 2) * (m₁ : ℝ) * p) →
        (∑ a : Fin 20, ∑ b : Fin 20, #(del a b) = M_lim - rem) →
        ∃ (nt : ℕ) (V : Fin 20 → Finset (Fin N)),
          (9 / 10 : ℝ) * m₁ ≤ nt ∧ nt ≤ m₁ ∧
          (∀ a, V a ⊆ U a ∧ Disjoint (V a) Bad_all ∧ #(V a) = nt) ∧
          (∀ a b, a ≠ b → ∀ u ∈ V a, (d₀ / 2) * (nt : ℝ) * p ≤ ((V b).filter (F.Adj u)).card) := by
    intro rem
    induction rem with
    | zero =>
      intro _ W del hW hdel hdiag hdeg hsum
      exfalso
      simp only [Nat.sub_zero] at hW hsum
      -- Pigeonhole over the 380 off-diagonal pairs (a, b)
      have hpair : ∃ a b : Fin 20, a ≠ b ∧ Nat.ceil (ε * m₁) + 1 ≤ #(del a b) := by
        by_contra hall
        push Not at hall
        have hsum_le : ∑ a : Fin 20, ∑ b : Fin 20, #(del a b) ≤
            ∑ a : Fin 20, ∑ b : Fin 20, (if a ≠ b then Nat.ceil (ε * m₁) else 0) := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b _
          split_ifs with hne
          · have := hall a b hne; omega
          · push Not at hne; subst hne; rw [hdiag a, Finset.card_empty]
        have hoff : ∑ a : Fin 20, ∑ b : Fin 20, (if a ≠ b then Nat.ceil (ε * m₁) else 0) =
            380 * Nat.ceil (ε * m₁) := by
          have h1 : ∀ a : Fin 20, ∑ b : Fin 20, (if a ≠ b then Nat.ceil (ε * m₁) else 0) =
              19 * Nat.ceil (ε * m₁) := by
            intro a
            rw [← Finset.sum_filter]
            rw [Finset.sum_const, smul_eq_mul]
            have hc : #(Finset.univ.filter fun b : Fin 20 => a ≠ b) = 19 := by
              have hEq : (Finset.univ.filter fun b : Fin 20 => a ≠ b) = Finset.univ.erase a := by
                ext b; simp [ne_comm]
              rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
            rw [hc]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
        dsimp only [M_lim] at hsum
        omega
      obtain ⟨a₀, b₀, hne, hDbig⟩ := hpair
      set D := del a₀ b₀
      have hDsub : D ⊆ U a₀ := (hdel a₀ b₀).1.trans ((hW₀_sub a₀).trans Finset.sdiff_subset)
      have hWsub : W b₀ ⊆ U b₀ := (hW b₀).1.trans ((hW₀_sub b₀).trans Finset.sdiff_subset)
      have hDsz : ε * #(U a₀) ≤ #D := by
        rw [hUsz a₀]
        have h1 : ε * m₁ ≤ (Nat.ceil (ε * m₁) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (ε * m₁) : ℝ) ≤ (#D : ℝ) := by exact_mod_cast (by omega : Nat.ceil (ε * m₁) ≤ #D)
        exact le_trans h1 h2
      have hWsz_ge : (9 / 10 : ℝ) * m₁ ≤ #(W b₀) := by
        rw [(hW b₀).2]
        have hcast : ((t₀ - M_lim : ℕ) : ℝ) = (t₀ : ℝ) - (M_lim : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]; exact ht₀_sub_M
      have hWsz : ε * #(U b₀) ≤ #(W b₀) := by
        rw [hUsz b₀]
        have : ε ≤ 9 / 10 := by linarith
        exact le_trans (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)) hWsz_ge
      obtain ⟨hreg, hdens⟩ := hUreg a₀ b₀ hne
      have hreg' := hreg D hDsub (W b₀) hWsub hDsz hWsz
      have hlow : d₀ - ε ≤ sDens F p D (W b₀) := by
        have := (abs_le.mp hreg').1; linarith
      have hD_pos : (0 : ℝ) < #D := by
        have : 0 < #D := by omega
        exact_mod_cast this
      have hW_pos : (0 : ℝ) < #(W b₀) := lt_of_lt_of_le (by positivity) hWsz_ge
      have hD_ne : D.Nonempty := Finset.card_pos.mp (by exact_mod_cast hD_pos)
      have hden : (0 : ℝ) < (#D : ℝ) * (#(W b₀) : ℝ) * p := mul_pos (mul_pos hD_pos hW_pos) hp
      have he_ge : (d₀ - ε) * ((#D : ℝ) * (#(W b₀) : ℝ) * p) ≤ eCount F D (W b₀) :=
        (le_div_iff₀ hden).mp hlow
      have he_lt : eCount F D (W b₀) < (#D : ℝ) * ((d₀ / 2) * (m₁ : ℝ) * p) := by
        rw [eCount_eq_sum_deg]
        calc ∑ u ∈ D, (((W b₀).filter (F.Adj u)).card : ℝ)
            < ∑ _u ∈ D, ((d₀ / 2) * (m₁ : ℝ) * p) :=
              Finset.sum_lt_sum_of_nonempty hD_ne (fun u hu => hdeg a₀ b₀ u hu)
          _ = (#D : ℝ) * ((d₀ / 2) * (m₁ : ℝ) * p) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : (d₀ / 2) * (m₁ : ℝ) ≤ (d₀ - ε) * (#(W b₀) : ℝ) := by
        have h2 : (d₀ / 2) * (m₁ : ℝ) ≤ (5 / 9 : ℝ) * d₀ * (#(W b₀) : ℝ) := by
          have : (m₁ : ℝ) ≤ (10 / 9 : ℝ) * (#(W b₀) : ℝ) := by linarith only [hWsz_ge]
          calc (d₀ / 2) * (m₁ : ℝ) ≤ (d₀ / 2) * ((10 / 9 : ℝ) * (#(W b₀) : ℝ)) :=
                mul_le_mul_of_nonneg_left this (div_nonneg hd₀.le (by norm_num))
            _ = (5 / 9 : ℝ) * d₀ * (#(W b₀) : ℝ) := by ring
        have h3 : (5 / 9 : ℝ) * d₀ ≤ d₀ - ε := by linarith only [hε_d, hd₀]
        exact le_trans h2 (mul_le_mul_of_nonneg_right h3 hW_pos.le)
      have h4 : (#D : ℝ) * ((d₀ / 2) * (m₁ : ℝ) * p) ≤ (d₀ - ε) * ((#D : ℝ) * (#(W b₀) : ℝ) * p) := by
        have hL : (#D : ℝ) * ((d₀ / 2) * (m₁ : ℝ) * p) = ((#D : ℝ) * p) * ((d₀ / 2) * (m₁ : ℝ)) := by ring
        have hR : (d₀ - ε) * ((#D : ℝ) * (#(W b₀) : ℝ) * p) = ((#D : ℝ) * p) * ((d₀ - ε) * (#(W b₀) : ℝ)) := by ring
        rw [hL, hR]
        exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hD_pos.le hp.le)
      linarith only [he_ge, he_lt, h4]
    | succ rem ih =>
      intro hrem W del hW hdel hdiag hdeg hsum
      by_cases hgood : ∀ a b : Fin 20, a ≠ b → ∀ u ∈ W a,
          (d₀ / 2) * (m₁ : ℝ) * p ≤ ((W b).filter (F.Adj u)).card
      · refine ⟨t₀ - (M_lim - (rem + 1)), W, ?_, ?_, ?_, ?_⟩
        · have hsub : M_lim - (rem + 1) ≤ M_lim := Nat.sub_le _ _
          have h1 : t₀ - M_lim ≤ t₀ - (M_lim - (rem + 1)) := Nat.sub_le_sub_left hsub t₀
          have h2 : ((t₀ - M_lim : ℕ) : ℝ) = (t₀ : ℝ) - (M_lim : ℝ) := Nat.cast_sub (by omega)
          have h3 : ((t₀ - M_lim : ℕ) : ℝ) ≤ ((t₀ - (M_lim - (rem + 1)) : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        · omega
        · intro a
          have hsub := (hW a).1.trans (hW₀_sub a)
          exact ⟨hsub.trans Finset.sdiff_subset,
            Disjoint.mono_left hsub disjoint_sdiff_self_left, (hW a).2⟩
        · intro a b hne u hu
          have hnt_le : ((t₀ - (M_lim - (rem + 1)) : ℕ) : ℝ) ≤ (m₁ : ℝ) := by
            exact_mod_cast (by omega : t₀ - (M_lim - (rem + 1)) ≤ m₁)
          calc (d₀ / 2) * ((t₀ - (M_lim - (rem + 1)) : ℕ) : ℝ) * p
              = ((d₀ / 2) * p) * ((t₀ - (M_lim - (rem + 1)) : ℕ) : ℝ) := by ring
            _ ≤ ((d₀ / 2) * p) * (m₁ : ℝ) := mul_le_mul_of_nonneg_left hnt_le (by positivity)
            _ = (d₀ / 2) * (m₁ : ℝ) * p := by ring
            _ ≤ ((W b).filter (F.Adj u)).card := hgood a b hne u hu
      · push Not at hgood
        obtain ⟨a₀, b₀, hne, u₀, hu₀W, hu₀deg⟩ := hgood
        have hWne : ∀ c : Fin 20, (W c).Nonempty := by
          intro c
          apply Finset.card_pos.mp
          rw [(hW c).2]; omega
        choose pick hpick using hWne
        set W' : Fin 20 → Finset (Fin N) := fun c =>
          if c = a₀ then (W c).erase u₀ else (W c).erase (pick c)
        set del' : Fin 20 → Fin 20 → Finset (Fin N) := fun a b =>
          if a = a₀ ∧ b = b₀ then insert u₀ (del a b) else del a b
        have hW'_sub_W : ∀ c, W' c ⊆ W c := by
          intro c; dsimp only [W']; split_ifs <;> exact Finset.erase_subset _ _
        have hstep_eq : M_lim - rem = (M_lim - (rem + 1)) + 1 := by omega
        apply ih (by omega) W' del'
        · intro c
          refine ⟨(hW'_sub_W c).trans (hW c).1, ?_⟩
          dsimp only [W']
          split_ifs with hc
          · subst hc; rw [Finset.card_erase_of_mem hu₀W, (hW c).2]; omega
          · rw [Finset.card_erase_of_mem (hpick c), (hW c).2]; omega
        · intro a b
          dsimp only [del']
          split_ifs with hab
          · obtain ⟨rfl, rfl⟩ := hab
            refine ⟨Finset.insert_subset ((hW a).1 hu₀W) (hdel a b).1, ?_⟩
            rw [Finset.disjoint_insert_right]
            refine ⟨?_, Disjoint.mono_left (hW'_sub_W a) (hdel a b).2⟩
            dsimp only [W']; rw [if_pos rfl]; exact Finset.notMem_erase u₀ (W a)
          · exact ⟨(hdel a b).1, Disjoint.mono_left (hW'_sub_W a) (hdel a b).2⟩
        · intro a
          dsimp only [del']
          rw [if_neg (fun h => hne (h.1.symm.trans h.2))]
          exact hdiag a
        · intro a b u hu
          have hsub : (W' b).filter (F.Adj u) ⊆ (W b).filter (F.Adj u) :=
            Finset.filter_subset_filter _ (hW'_sub_W b)
          have hle : (((W' b).filter (F.Adj u)).card : ℝ) ≤ (((W b).filter (F.Adj u)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          dsimp only [del'] at hu
          split_ifs at hu with hab
          · obtain ⟨rfl, rfl⟩ := hab
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact lt_of_le_of_lt hle hu₀deg
            · exact lt_of_le_of_lt hle (hdeg a b u hu')
          · exact lt_of_le_of_lt hle (hdeg a b u hu)
        · have hu₀_not : u₀ ∉ del a₀ b₀ := Finset.disjoint_left.mp (hdel a₀ b₀).2 hu₀W
          have hsum_inc : ∑ a : Fin 20, ∑ b : Fin 20, #(del' a b) =
              (∑ a : Fin 20, ∑ b : Fin 20, #(del a b)) + 1 := by
            have h1 : ∀ a : Fin 20, ∑ b : Fin 20, #(del' a b) =
                (∑ b : Fin 20, #(del a b)) + if a = a₀ then 1 else 0 := by
              intro a
              by_cases ha : a = a₀
              · subst ha
                rw [if_pos rfl]
                have h2 : ∀ b : Fin 20, #(del' a b) = #(del a b) + if b = b₀ then 1 else 0 := by
                  intro b
                  dsimp only [del']
                  by_cases hb : b = b₀
                  · subst hb; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, Finset.card_insert_of_notMem hu₀_not]
                  · rw [if_neg (fun h => hb h.2), if_neg hb, add_zero]
                simp_rw [h2]
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
              · rw [if_neg ha, add_zero]
                refine Finset.sum_congr rfl fun b _ => ?_
                dsimp only [del']; rw [if_neg (fun h => ha h.1)]
            simp_rw [h1]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
          rw [hsum_inc, hsum, hstep_eq]
  exact hloop M_lim le_rfl W₀ (fun _ _ => ∅)
    (fun a => ⟨Finset.Subset.rfl, by simp [hW₀_card a]⟩)
    (fun a b => ⟨Finset.empty_subset _, Finset.disjoint_empty_right _⟩)
    (fun _ => rfl)
    (fun _ _ _ h => by simp at h)
    (by simp)

private lemma assemble_host_output {N ℓ m₁ nt : ℕ} {Γ R F₀ : SimpleGraph (Fin N)}
    {p d₀ ε₃ αr c c₀ K₀ : ℝ}
    (hR : R ≤ Γ) (hF₀_col : F₀ ≤ R ∨ F₀ ≤ Γ \ R)
    (hp : 0 < p) (hd₀ : 0 < d₀)
    (hε₃ : 0 < ε₃)
    (hαr : 0 < αr) (hc : 0 < c) (hc_c₀ : c ≤ c₀) (hc_αr : c ≤ αr / 4) (hc_dα : c ≤ d₀ * αr / 100)
    (hK₀ : 0 < K₀)
    (hm₁_ge : 2 * αr * (N : ℝ) ≤ m₁) (hnt_ge : (9 / 10 : ℝ) * m₁ ≤ nt) (_hnt_le : nt ≤ m₁)
    (hK_pad : K₀ / p + 1 ≤ c * (N : ℝ)) (hcN_le : c * (N : ℝ) ≤ N)
    (hNp2 : 12 * K₀ / (d₀ * αr) ≤ (N : ℝ) * p ^ 2)
    (hNp : 20 ≤ d₀ * αr * (N : ℝ) * p)
    (hup : ∀ U W : Finset (Fin N), K₀ / p ≤ #U → K₀ / p ≤ #W → sDens Γ p U W ≤ 3 / 2)
    (hCyc : ∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c₀ * (N : ℝ) →
      ∀ (u : Fin L → Fin N) (S : Fin L → Finset (Fin N)),
        (∀ x, #(Finset.univ.filter (u · = x)) ≤ 3) →
        (∀ r, Disjoint (S r) (S (r + 1)) ∧ (∀ v ∈ S r, F₀.Adj (u r) v) ∧
          d₀ * αr * (N : ℝ) * p / 100 ≤ #(S r)) →
        (∀ r, ∀ A ⊆ S r, ∀ B ⊆ S (r + 1),
          (100 * ε₃ / d₀) * #(S r) ≤ #A → (100 * ε₃ / d₀) * #(S (r + 1)) ≤ #B →
          d₀ / 16 ≤ sDens F₀ p A B) →
        ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀.Adj (f r) (f (r + 1)))
    (U V : Fin 20 → Finset (Fin N)) (Bad : Fin 20 → Fin 20 → Finset (Fin N))
    (V₂₁ : Finset (Fin N))
    (hUdisj : ∀ a b, a ≠ b → Disjoint (U a) (U b))
    (hUsz : ∀ a, #(U a) = m₁)
    (hVsub : ∀ a, V a ⊆ U a) (hVsz : ∀ a, #(V a) = nt)
    (hVdisj21 : ∀ a, Disjoint (U a) V₂₁)
    (hV₂₁_sz : αr * (N : ℝ) ≤ #V₂₁)
    (hBad_prop : ∀ a b, a ≠ b →
      ∀ x ∉ Bad a b ∪ U a ∪ U b, ∀ y ∉ Bad a b ∪ U a ∪ U b,
      ∀ S₁ ⊆ (U a).filter (F₀.Adj x), ∀ S₂ ⊆ (U b).filter (F₀.Adj y),
        ε₃ * #(U a) * p ≤ #S₁ → ε₃ * #(U b) * p ≤ #S₂ → d₀ / 16 ≤ sDens F₀ p S₁ S₂)
    (hV_no_Bad : ∀ a b c, b ≠ c → Disjoint (V a) (Bad b c))
    (h21_no_Bad : ∀ b c, b ≠ c → Disjoint V₂₁ (Bad b c))
    (hV_deg : ∀ a b, a ≠ b → ∀ u ∈ V a, (d₀ / 2) * (nt : ℝ) * p ≤ ((V b).filter (F₀.Adj u)).card)
    (h21_deg : ∀ u ∈ V₂₁, ∀ a, (d₀ / 2) * (nt : ℝ) * p ≤ ((V a).filter (F₀.Adj u)).card)
    (hP1 : ∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * (N : ℝ) →
      T.IsTree → T.maxDegree ≤ 400 * ℓ →
      ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁,
        ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F₀.Adj (ψ x).1 (ψ y).1) :
    open scoped Classical in
    ∃ (F₀' : SimpleGraph (Fin N)) (V' : Fin 10 → Fin 2 → Finset (Fin N)) (V₂₁' : Finset (Fin N))
      (nt' : ℕ) (p' d' K₀' : ℝ),
      (F₀' ≤ R ∨ F₀' ≤ Γ \ R) ∧ 0 < p' ∧ 0 < d' ∧ 0 < K₀' ∧
      16 * c * N * p' < nt' * d' ∧ 3 * K₀' / p' ≤ nt' * d' / 4 ∧ 1 ≤ nt' * d' / 20 ∧
      2 * c * N ≤ V₂₁'.card ∧ (∀ a b, (V' a b).card = nt' ∧ Disjoint (V' a b) V₂₁') ∧
      (∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (V' a₁ b₁) (V' a₂ b₂)) ∧
      (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * N →
        T.IsTree → T.maxDegree ≤ 400 * ℓ →
        ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁',
          ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F₀'.Adj (ψ x).1 (ψ y).1) ∧
      (∀ u a b, (u ∈ V₂₁' ∨ ∃ a' b', a' ≠ a ∧ u ∈ V' a' b') →
        nt' * d' / 2 ≤ ((V' a b).filter (F₀'.Adj u)).card) ∧
      (∀ U' X' : Finset (Fin N), K₀' / p' ≤ U'.card → (X'.card : ℝ) ≤ c * N →
        Disjoint X' V₂₁' →
        ((U' ×ˢ X').filter (fun e => F₀'.Adj e.1 e.2)).card ≤ 4 * U'.card * (c * N) * p') ∧
      (∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c * N →
        ∀ (col : Fin L → Fin 10) (bit : Fin L → Fin 2) (u : Fin L → Fin N)
          (S : Fin L → Finset (Fin N)),
          (∀ r, col r ≠ col (r + 1)) →
          (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
          (∀ r, u r ∈ V₂₁' ∨ ∃ a' b', a' ≠ col r ∧ a' ≠ col (r + 1) ∧ a' ≠ col (r - 1) ∧ u r ∈ V' a' b') →
          (∀ r, S r ⊆ (V' (col r) (bit r)).filter (F₀'.Adj (u r)) ∧ nt' * d' / 20 ≤ (S r).card) →
          ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀'.Adj (f r) (f (r + 1))) := by
  classical
  have hF₀_le_Γ : F₀ ≤ Γ := by
    rcases hF₀_col with h | h
    · exact h.trans hR
    · intro x y hxy; have h1 := h hxy; rw [SimpleGraph.sdiff_adj] at h1; exact h1.1
  set idx : Fin 10 → Fin 2 → Fin 20 := fun a b => ⟨2 * a.1 + b.1, by omega⟩
  have hidx_inj : ∀ a₁ b₁ a₂ b₂, idx a₁ b₁ = idx a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h
    have hv : 2 * a₁.1 + b₁.1 = 2 * a₂.1 + b₂.1 := congrArg Fin.val h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  set V' : Fin 10 → Fin 2 → Finset (Fin N) := fun a b => V (idx a b)
  set d' : ℝ := d₀ * p
  have hnt_ge_αr : αr * (N : ℝ) ≤ (nt : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < d₀ * αr * (N : ℝ) * p := by linarith
    by_contra hle; push Not at hle
    have : (N : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [this] at hNp; norm_num at hNp
  refine ⟨F₀, V', V₂₁, nt, p, d', K₀, hF₀_col, hp, mul_pos hd₀ hp, hK₀, ?_, ?_, ?_, ?_, ?_, ?_, hP1, ?_, ?_, ?_⟩
  · -- 16 * c * N * p < nt * d'
    have h1 : 16 * c * (N : ℝ) * p ≤ (16 / 100 : ℝ) * d₀ * αr * (N : ℝ) * p := by
      have : 16 * c ≤ (16 / 100 : ℝ) * d₀ * αr := by linarith
      calc 16 * c * (N : ℝ) * p = (16 * c) * ((N : ℝ) * p) := by ring
        _ ≤ ((16 / 100 : ℝ) * d₀ * αr) * ((N : ℝ) * p) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (16 / 100 : ℝ) * d₀ * αr * (N : ℝ) * p := by ring
    have h2 : d₀ * αr * (N : ℝ) * p ≤ (nt : ℝ) * d' := by
      calc d₀ * αr * (N : ℝ) * p = (αr * (N : ℝ)) * d' := by dsimp only [d']; ring
        _ ≤ (nt : ℝ) * d' := mul_le_mul_of_nonneg_right hnt_ge_αr (by positivity)
    have hpos : 0 < d₀ * αr * (N : ℝ) * p := by positivity
    linarith
  · -- 3 * K₀ / p ≤ nt * d' / 4
    have h1 : 3 * K₀ / p ≤ d₀ * αr * (N : ℝ) * p / 4 := by
      have hmul : 12 * K₀ ≤ d₀ * αr * ((N : ℝ) * p ^ 2) := by
        have hda : 0 < d₀ * αr := mul_pos hd₀ hαr
        exact (div_le_iff₀ hda).mp hNp2 |>.trans_eq (by ring)
      rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    have h2 : d₀ * αr * (N : ℝ) * p / 4 ≤ (nt : ℝ) * d' / 4 := by
      have : d₀ * αr * (N : ℝ) * p ≤ (nt : ℝ) * d' := by
        calc d₀ * αr * (N : ℝ) * p = (αr * (N : ℝ)) * d' := by dsimp only [d']; ring
          _ ≤ (nt : ℝ) * d' := mul_le_mul_of_nonneg_right hnt_ge_αr (by positivity)
      linarith
    exact le_trans h1 h2
  · -- 1 ≤ nt * d' / 20
    have : d₀ * αr * (N : ℝ) * p ≤ (nt : ℝ) * d' := by
      calc d₀ * αr * (N : ℝ) * p = (αr * (N : ℝ)) * d' := by dsimp only [d']; ring
        _ ≤ (nt : ℝ) * d' := mul_le_mul_of_nonneg_right hnt_ge_αr (by positivity)
    linarith
  · -- 2 * c * N ≤ V₂₁.card
    have : 2 * c * (N : ℝ) ≤ αr * (N : ℝ) := by
      have : 2 * c ≤ αr := by linarith
      exact mul_le_mul_of_nonneg_right this hN_pos.le
    exact le_trans this hV₂₁_sz
  · -- V' card and disjointness from V₂₁
    intro a b
    exact ⟨hVsz (idx a b), Disjoint.mono_left (hVsub (idx a b)) (hVdisj21 (idx a b))⟩
  · -- Pairwise disjointness of V'
    intro a₁ b₁ a₂ b₂ hne
    have hne' : idx a₁ b₁ ≠ idx a₂ b₂ := fun h => by
      obtain ⟨rfl, rfl⟩ := hidx_inj a₁ b₁ a₂ b₂ h
      exact hne rfl
    exact Disjoint.mono (hVsub _) (hVsub _) (hUdisj _ _ hne')
  · -- P2: degree into V' a b
    intro u a b hu
    have hgoal : (d₀ / 2) * (nt : ℝ) * p = (nt : ℝ) * d' / 2 := by dsimp only [d']; ring
    rw [← hgoal]
    rcases hu with hu21 | ⟨a', b', ha'ne, huV⟩
    · exact h21_deg u hu21 (idx a b)
    · have hne : idx a' b' ≠ idx a b := fun h => ha'ne (hidx_inj a' b' a b h).1
      exact hV_deg (idx a' b') (idx a b) hne u huV
  · -- P3: upper-uniformity of F₀
    intro U' X' hU' hX' _
    have h1 : (#((U' ×ˢ X').filter fun e => F₀.Adj e.1 e.2) : ℝ) = eCount F₀ U' X' := rfl
    rw [h1]
    have h2 : eCount F₀ U' X' ≤ eCount Γ U' X' := eCount_le_of_le hF₀_le_Γ U' X'
    have h3 : eCount Γ U' X' ≤ (3 / 2) * (#U' : ℝ) * (c * (N : ℝ)) * p :=
      upper_unif_pad hp hK₀ hup U' X' hU' hX' hK_pad hcN_le
    have hnn : 0 ≤ (#U' : ℝ) * (c * (N : ℝ)) * p := by positivity
    linarith
  · -- P4: cycle embedding via GKRS + hCyc
    intro L hL_nz hL_ge hL_le col bit u S hcol_ne hu_mult hu_loc hS_prop
    have hL_c₀ : (L : ℝ) ≤ c₀ * (N : ℝ) :=
      le_trans hL_le (mul_le_mul_of_nonneg_right hc_c₀ hN_pos.le)
    refine hCyc L hL_ge hL_c₀ u S hu_mult ?_ ?_
    · intro r
      refine ⟨?_, ?_, ?_⟩
      · have hne : idx (col r) (bit r) ≠ idx (col (r + 1)) (bit (r + 1)) :=
          fun h => hcol_ne r (hidx_inj _ _ _ _ h).1
        have hdisj := Disjoint.mono (hVsub _) (hVsub _) (hUdisj _ _ hne)
        exact Disjoint.mono ((hS_prop r).1.trans (Finset.filter_subset _ _))
          ((hS_prop (r + 1)).1.trans (Finset.filter_subset _ _)) hdisj
      · intro v hv
        exact (Finset.mem_filter.mp ((hS_prop r).1 hv)).2
      · have h1 : d₀ * αr * (N : ℝ) * p / 100 ≤ (nt : ℝ) * d' / 20 := by
          have : d₀ * αr * (N : ℝ) * p ≤ (nt : ℝ) * d' := by
            calc d₀ * αr * (N : ℝ) * p = (αr * (N : ℝ)) * d' := by dsimp only [d']; ring
              _ ≤ (nt : ℝ) * d' := mul_le_mul_of_nonneg_right hnt_ge_αr (by positivity)
          linarith
        exact le_trans h1 (hS_prop r).2
    · intro r A hAsub B hBsub hAsz hBsz
      set i₁ := idx (col r) (bit r)
      set i₂ := idx (col (r + 1)) (bit (r + 1))
      have hi_ne : i₁ ≠ i₂ := fun h => hcol_ne r (hidx_inj _ _ _ _ h).1
      have hu1_not : u r ∉ Bad i₁ i₂ ∪ U i₁ ∪ U i₂ := by
        simp only [Finset.mem_union, not_or]
        rcases hu_loc r with hu21 | ⟨a', b', h1, h2, _, huV⟩
        · exact ⟨⟨Finset.disjoint_left.mp (h21_no_Bad i₁ i₂ hi_ne) hu21,
            Finset.disjoint_right.mp (hVdisj21 i₁) hu21⟩,
            Finset.disjoint_right.mp (hVdisj21 i₂) hu21⟩
        · have hne1 : idx a' b' ≠ i₁ := fun h => h1 (hidx_inj _ _ _ _ h).1
          have hne2 : idx a' b' ≠ i₂ := fun h => h2 (hidx_inj _ _ _ _ h).1
          exact ⟨⟨Finset.disjoint_left.mp (hV_no_Bad (idx a' b') i₁ i₂ hi_ne) huV,
            Finset.disjoint_left.mp (hUdisj _ _ hne1) (hVsub _ huV)⟩,
            Finset.disjoint_left.mp (hUdisj _ _ hne2) (hVsub _ huV)⟩
      have hu2_not : u (r + 1) ∉ Bad i₁ i₂ ∪ U i₁ ∪ U i₂ := by
        simp only [Finset.mem_union, not_or]
        rcases hu_loc (r + 1) with hu21 | ⟨a', b', h1, _, h3, huV⟩
        · exact ⟨⟨Finset.disjoint_left.mp (h21_no_Bad i₁ i₂ hi_ne) hu21,
            Finset.disjoint_right.mp (hVdisj21 i₁) hu21⟩,
            Finset.disjoint_right.mp (hVdisj21 i₂) hu21⟩
        · rw [add_sub_cancel_right] at h3
          have hne1 : idx a' b' ≠ i₁ := fun h => h3 (hidx_inj _ _ _ _ h).1
          have hne2 : idx a' b' ≠ i₂ := fun h => h1 (hidx_inj _ _ _ _ h).1
          exact ⟨⟨Finset.disjoint_left.mp (hV_no_Bad (idx a' b') i₁ i₂ hi_ne) huV,
            Finset.disjoint_left.mp (hUdisj _ _ hne1) (hVsub _ huV)⟩,
            Finset.disjoint_left.mp (hUdisj _ _ hne2) (hVsub _ huV)⟩
      have hAsub' : A ⊆ (U i₁).filter (F₀.Adj (u r)) :=
        hAsub.trans ((hS_prop r).1.trans (Finset.filter_subset_filter _ (hVsub i₁)))
      have hBsub' : B ⊆ (U i₂).filter (F₀.Adj (u (r + 1))) :=
        hBsub.trans ((hS_prop (r + 1)).1.trans (Finset.filter_subset_filter _ (hVsub i₂)))
      have hAsz' : ε₃ * #(U i₁) * p ≤ #A := by
        rw [hUsz i₁]
        have hS1 : (9 / 200 : ℝ) * d₀ * (m₁ : ℝ) * p ≤ #(S r) := by
          have h1 : (9 / 200 : ℝ) * d₀ * (m₁ : ℝ) * p ≤ (nt : ℝ) * d' / 20 := by
            calc (9 / 200 : ℝ) * d₀ * (m₁ : ℝ) * p
                = ((9 / 10 : ℝ) * (m₁ : ℝ)) * (d' / 20) := by dsimp only [d']; ring
              _ ≤ (nt : ℝ) * (d' / 20) := mul_le_mul_of_nonneg_right hnt_ge (by positivity)
              _ = (nt : ℝ) * d' / 20 := by ring
          exact le_trans h1 (hS_prop r).2
        have h2 : (100 * ε₃ / d₀) * ((9 / 200 : ℝ) * d₀ * (m₁ : ℝ) * p) = (9 / 2 : ℝ) * ε₃ * (m₁ : ℝ) * p := by
          field_simp [hd₀.ne']; ring
        have h3 : ε₃ * (m₁ : ℝ) * p ≤ (9 / 2 : ℝ) * ε₃ * (m₁ : ℝ) * p := by
          have : 0 ≤ ε₃ * (m₁ : ℝ) * p := by positivity
          linarith
        exact le_trans h3 (by rw [← h2]; exact le_trans (mul_le_mul_of_nonneg_left hS1 (by positivity)) hAsz)
      have hBsz' : ε₃ * #(U i₂) * p ≤ #B := by
        rw [hUsz i₂]
        have hS2 : (9 / 200 : ℝ) * d₀ * (m₁ : ℝ) * p ≤ #(S (r + 1)) := by
          have h1 : (9 / 200 : ℝ) * d₀ * (m₁ : ℝ) * p ≤ (nt : ℝ) * d' / 20 := by
            calc (9 / 200 : ℝ) * d₀ * (m₁ : ℝ) * p
                = ((9 / 10 : ℝ) * (m₁ : ℝ)) * (d' / 20) := by dsimp only [d']; ring
              _ ≤ (nt : ℝ) * (d' / 20) := mul_le_mul_of_nonneg_right hnt_ge (by positivity)
              _ = (nt : ℝ) * d' / 20 := by ring
          exact le_trans h1 (hS_prop (r + 1)).2
        have h2 : (100 * ε₃ / d₀) * ((9 / 200 : ℝ) * d₀ * (m₁ : ℝ) * p) = (9 / 2 : ℝ) * ε₃ * (m₁ : ℝ) * p := by
          field_simp [hd₀.ne']; ring
        have h3 : ε₃ * (m₁ : ℝ) * p ≤ (9 / 2 : ℝ) * ε₃ * (m₁ : ℝ) * p := by
          have : 0 ≤ ε₃ * (m₁ : ℝ) * p := by positivity
          linarith
        exact le_trans h3 (by rw [← h2]; exact le_trans (mul_le_mul_of_nonneg_left hS2 (by positivity)) hBsz)
      exact hBad_prop i₁ i₂ hi_ne (u r) hu1_not (u (r + 1)) hu2_not A hAsub' B hBsub' hAsz' hBsz'

set_option maxHeartbeats 400000 in
private lemma case_almost_mono {N ℓ m₁ s₀ Kb : ℕ} {Γ R F₀ F₁ : SimpleGraph (Fin N)}
    {Hb : SimpleGraph (Fin (N / Kb))}
    {p d₀ c_H ε ε₂ ε₃ αr c c₀ K₀ : ℝ}
    (hR : R ≤ Γ) (hF₀_col : F₀ ≤ R ∨ F₀ ≤ Γ \ R)
    (hF₀_add : ∀ A B, eCount F₀ A B + eCount F₁ A B = eCount Γ A B)
    (hp : 0 < p) (hd₀ : 0 < d₀) (hd₀_le : d₀ ≤ 1 / 100)
    (hε : 0 < ε) (hε_le2 : ε ≤ ε₂) (hε_d : ε ≤ d₀ / 1000) (hε_small : ε ≤ 1 / 40000)
    (hε₃ : 0 < ε₃) (_hε₃_le : ε₃ ≤ d₀ / 1000)
    (hαr : 0 < αr) (hc : 0 < c) (hc_c₀ : c ≤ c₀) (hc_αr : c ≤ αr / 4) (hc_dα : c ≤ d₀ * αr / 100)
    (hc_cH : c * (N : ℝ) ≤ c_H * ((N / Kb : ℕ) : ℝ))
    (hK₀ : 0 < K₀)
    (hs₀_ge : 10 / d₀ + 2 ≤ (s₀ : ℝ))
    (hm₁_ge : 2 * αr * (N : ℝ) ≤ m₁) (hm₁_big : 100000 ≤ m₁)
    (hK_pad : K₀ / p + 1 ≤ c * (N : ℝ)) (hcN_le : c * (N : ℝ) ≤ N)
    (hNp2 : 12 * K₀ / (d₀ * αr) ≤ (N : ℝ) * p ^ 2)
    (hNp : 20 ≤ d₀ * αr * (N : ℝ) * p)
    (hup : ∀ U W : Finset (Fin N), K₀ / p ≤ #U → K₀ / p ≤ #W → sDens Γ p U W ≤ 3 / 2)
    (hlow : ∀ U W : Finset (Fin N), Disjoint U W → αr * (N : ℝ) ≤ #U → αr * (N : ℝ) ≤ #W → 3 / 4 ≤ sDens Γ p U W)
    (hEmb : ∀ W : Finset (Fin N), αr * (N : ℝ) ≤ #W → ∀ F ≤ Γ, (1 - 3 * d₀) * eCount Γ W W ≤ eCount F W W →
      ∃ φ : Fin (N / Kb) ↪ Fin N, Hb ≤ Γ.comap φ ∧
        (99 / 100 : ℝ) * ((N / Kb : ℕ) : ℝ) ≤ #(Finset.univ.filter (φ · ∈ W)) ∧
        (1 - 4 * d₀) * eCount Hb Finset.univ Finset.univ ≤ eCount (Hb ⊓ F.comap φ) Finset.univ Finset.univ)
    (hGKRS : ∀ A B : Finset (Fin N), Disjoint A B → αr * (N : ℝ) ≤ #A → αr * (N : ℝ) ≤ #B →
      d₀ / 4 ≤ sDens F₀ p A B → isSparseReg F₀ p ε₂ A B →
      ∃ Bad : Finset (Fin N), (#Bad : ℝ) ≤ d₀ * αr * (N : ℝ) / 100000 ∧
        ∀ x ∉ Bad ∪ A ∪ B, ∀ y ∉ Bad ∪ A ∪ B,
        ∀ S₁ ⊆ A.filter (F₀.Adj x), ∀ S₂ ⊆ B.filter (F₀.Adj y),
          ε₃ * #A * p ≤ #S₁ → ε₃ * #B * p ≤ #S₂ → d₀ / 16 ≤ sDens F₀ p S₁ S₂)
    (hCyc : ∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c₀ * (N : ℝ) →
      ∀ (u : Fin L → Fin N) (S : Fin L → Finset (Fin N)),
        (∀ x, #(Finset.univ.filter (u · = x)) ≤ 3) →
        (∀ r, Disjoint (S r) (S (r + 1)) ∧ (∀ v ∈ S r, F₀.Adj (u r) v) ∧
          d₀ * αr * (N : ℝ) * p / 100 ≤ #(S r)) →
        (∀ r, ∀ A ⊆ S r, ∀ B ⊆ S (r + 1),
          (100 * ε₃ / d₀) * #(S r) ≤ #A → (100 * ε₃ / d₀) * #(S (r + 1)) ≤ #B →
          d₀ / 16 ≤ sDens F₀ p A B) →
        ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀.Adj (f r) (f (r + 1)))
    (hHb_rob : ∀ (W : Finset (Fin (N / Kb))), (99 / 100 : ℝ) * ((N / Kb : ℕ) : ℝ) ≤ #W →
      ∀ F ≤ Hb, (1 - 4 * d₀) * (Hb.edgeSet.ncard : ℝ) ≤ (F.edgeSet.ncard : ℝ) →
      ∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c_H * ((N / Kb : ℕ) : ℝ) →
        T.IsTree → T.maxDegree ≤ 400 * ℓ →
        ∃ ψ : Fin m × Fin (400 * ℓ) ↪ W,
          ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F.Adj (ψ x).1 (ψ y).1)
    (U : Fin (20 + s₀) → Finset (Fin N))
    (hUdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hUsz : ∀ i, #(U i) = m₁)
    (hUreg : ∀ i j, i ≠ j → isSparseReg F₀ p ε (U i) (U j))
    (hUlight : ∀ i j, i ≠ j → sDens F₁ p (U i) (U j) < d₀) :
    open scoped Classical in
    ∃ (F₀' : SimpleGraph (Fin N)) (V' : Fin 10 → Fin 2 → Finset (Fin N)) (V₂₁' : Finset (Fin N))
      (nt' : ℕ) (p' d' K₀' : ℝ),
      (F₀' ≤ R ∨ F₀' ≤ Γ \ R) ∧ 0 < p' ∧ 0 < d' ∧ 0 < K₀' ∧
      16 * c * N * p' < nt' * d' ∧ 3 * K₀' / p' ≤ nt' * d' / 4 ∧ 1 ≤ nt' * d' / 20 ∧
      2 * c * N ≤ V₂₁'.card ∧ (∀ a b, (V' a b).card = nt' ∧ Disjoint (V' a b) V₂₁') ∧
      (∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (V' a₁ b₁) (V' a₂ b₂)) ∧
      (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * N →
        T.IsTree → T.maxDegree ≤ 400 * ℓ →
        ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁',
          ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F₀'.Adj (ψ x).1 (ψ y).1) ∧
      (∀ u a b, (u ∈ V₂₁' ∨ ∃ a' b', a' ≠ a ∧ u ∈ V' a' b') →
        nt' * d' / 2 ≤ ((V' a b).filter (F₀'.Adj u)).card) ∧
      (∀ U' X' : Finset (Fin N), K₀' / p' ≤ U'.card → (X'.card : ℝ) ≤ c * N →
        Disjoint X' V₂₁' →
        ((U' ×ˢ X').filter (fun e => F₀'.Adj e.1 e.2)).card ≤ 4 * U'.card * (c * N) * p') ∧
      (∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c * N →
        ∀ (col : Fin L → Fin 10) (bit : Fin L → Fin 2) (u : Fin L → Fin N)
          (S : Fin L → Finset (Fin N)),
          (∀ r, col r ≠ col (r + 1)) →
          (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
          (∀ r, u r ∈ V₂₁' ∨ ∃ a' b', a' ≠ col r ∧ a' ≠ col (r + 1) ∧ a' ≠ col (r - 1) ∧ u r ∈ V' a' b') →
          (∀ r, S r ⊆ (V' (col r) (bit r)).filter (F₀'.Adj (u r)) ∧ nt' * d' / 20 ≤ (S r).card) →
          ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀'.Adj (f r) (f (r + 1))) := by
  classical
  have hF₀_le_Γ : F₀ ≤ Γ := by
    rcases hF₀_col with h | h
    · exact h.trans hR
    · intro x y hxy; have h1 := h hxy; rw [SimpleGraph.sdiff_adj] at h1; exact h1.1
  have hF₁_le_Γ : ∀ A B, eCount F₁ A B ≤ eCount Γ A B := fun A B => by
    have := hF₀_add A B; have := eCount_nonneg F₀ A B; linarith
  have hsDens_add : ∀ A B, sDens F₀ p A B + sDens F₁ p A B = sDens Γ p A B := by
    intro A B; unfold sDens; rw [← add_div, hF₀_add]
  have hUdense : ∀ i j, i ≠ j → d₀ ≤ sDens F₀ p (U i) (U j) := by
    intro i j hne
    have hdisj := hUdisj i j hne
    have hgi : αr * (N : ℝ) ≤ #(U i) := by rw [hUsz i]; linarith
    have hgj : αr * (N : ℝ) ≤ #(U j) := by rw [hUsz j]; linarith
    have hl := hlow (U i) (U j) hdisj hgi hgj
    have hlt := hUlight i j hne
    have hadd := hsDens_add (U i) (U j)
    linarith
  set U20 : Fin 20 → Finset (Fin N) := fun a => U ⟨a.1, by omega⟩
  set U_rest : Fin s₀ → Finset (Fin N) := fun i => U ⟨20 + i.1, by omega⟩
  have hU20_disj : ∀ a b : Fin 20, a ≠ b → Disjoint (U20 a) (U20 b) := by
    intro a b hne
    exact hUdisj _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
  have hU20_sz : ∀ a, #(U20 a) = m₁ := fun a => hUsz _
  have hU20_reg : ∀ a b : Fin 20, a ≠ b → isSparseReg F₀ p ε (U20 a) (U20 b) ∧ d₀ ≤ sDens F₀ p (U20 a) (U20 b) := by
    intro a b hne
    have hne' : (⟨a.1, by omega⟩ : Fin (20 + s₀)) ≠ ⟨b.1, by omega⟩ :=
      fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
    exact ⟨hUreg _ _ hne', hUdense _ _ hne'⟩
  -- Extract GKRS Bad sets for all a ≠ b in Fin 20
  have hBad_ex : ∀ a b : Fin 20, ∃ Bad : Finset (Fin N),
      (#Bad : ℝ) ≤ d₀ * αr * (N : ℝ) / 100000 ∧
      (a ≠ b → ∀ x ∉ Bad ∪ U20 a ∪ U20 b, ∀ y ∉ Bad ∪ U20 a ∪ U20 b,
        ∀ S₁ ⊆ (U20 a).filter (F₀.Adj x), ∀ S₂ ⊆ (U20 b).filter (F₀.Adj y),
          ε₃ * #(U20 a) * p ≤ #S₁ → ε₃ * #(U20 b) * p ≤ #S₂ → d₀ / 16 ≤ sDens F₀ p S₁ S₂) := by
    intro a b
    by_cases hne : a ≠ b
    · have hreg2 : isSparseReg F₀ p ε₂ (U20 a) (U20 b) := by
        intro A' hA' B' hB' hAsz hBsz
        have h1 := (hU20_reg a b hne).1 A' hA' B' hB'
          (le_trans (mul_le_mul_of_nonneg_right hε_le2 (Nat.cast_nonneg _)) hAsz)
          (le_trans (mul_le_mul_of_nonneg_right hε_le2 (Nat.cast_nonneg _)) hBsz)
        exact le_trans h1 hε_le2
      obtain ⟨Bad, hBsz, hBprop⟩ := hGKRS (U20 a) (U20 b) (hU20_disj a b hne)
        (by rw [hU20_sz]; linarith) (by rw [hU20_sz]; linarith)
        (by linarith [(hU20_reg a b hne).2]) hreg2
      exact ⟨Bad, hBsz, fun _ => hBprop⟩
    · exact ⟨∅, by simp; positivity, fun h => absurd h hne⟩
  choose Bad hBad_sz hBad_prop using hBad_ex
  set Bad_all := (Finset.univ ×ˢ Finset.univ).biUnion (fun ab : Fin 20 × Fin 20 => if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅)
  have hBad_all_card : (#Bad_all : ℝ) ≤ (d₀ / 500) * (m₁ : ℝ) := by
    have h1 : #Bad_all ≤ ∑ ab ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20)),
        #(if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅) := Finset.card_biUnion_le
    have h1r : (#Bad_all : ℝ) ≤ ∑ ab ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20)),
        (#(if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅) : ℝ) := by exact_mod_cast h1
    have h2 : ∑ ab ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20)),
        (#(if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅) : ℝ) ≤
        ∑ _ab ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20)), (d₀ * αr * (N : ℝ) / 100000) := by
      apply Finset.sum_le_sum; intro ab _
      split_ifs
      · exact hBad_sz ab.1 ab.2
      · rw [Finset.card_empty, Nat.cast_zero]
        exact div_nonneg (mul_nonneg (mul_nonneg hd₀.le hαr.le) (Nat.cast_nonneg _)) (by norm_num)
    have hcard_prod : #((Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20))) = 400 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hcard_prod, nsmul_eq_mul] at h2
    have h3 : (400 : ℝ) * (d₀ * αr * (N : ℝ) / 100000) ≤ (d₀ / 500) * (m₁ : ℝ) := by
      calc (400 : ℝ) * (d₀ * αr * (N : ℝ) / 100000)
          = (d₀ / 500) * (2 * αr * (N : ℝ)) := by ring
        _ ≤ (d₀ / 500) * (m₁ : ℝ) := mul_le_mul_of_nonneg_left hm₁_ge (by positivity)
    linarith
  have hBad_all_le20 : (#Bad_all : ℝ) ≤ (1 / 20 : ℝ) * (m₁ : ℝ) := by
    have : d₀ / 500 ≤ 1 / 20 := by linarith
    exact le_trans hBad_all_card (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))
  -- Trim the 20 clusters
  obtain ⟨nt, V, hnt_ge, hnt_le, hVprops, hVdeg⟩ :=
    trim_20_clusters F₀ hp hd₀ hε (by linarith) hε_small hm₁_big U20 hU20_sz hU20_reg Bad_all hBad_all_le20
  -- Build W_raw and V₂₁
  set W_raw := Finset.univ.biUnion U_rest
  have hUrest_disj : ((Finset.univ : Finset (Fin s₀)) : Set (Fin s₀)).PairwiseDisjoint U_rest := by
    intro i _ j _ hne
    exact hUdisj _ _ (fun h => hne (Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)))
  have hWraw_card : #W_raw = s₀ * m₁ := by
    rw [Finset.card_biUnion hUrest_disj]
    have : ∀ i : Fin s₀, #(U_rest i) = m₁ := fun i => hUsz _
    simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hWraw_disj_U20 : ∀ a : Fin 20, Disjoint (U20 a) W_raw := by
    intro a
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact hUdisj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
  set V₂₁ := W_raw.filter fun u => u ∉ Bad_all ∧ ∀ a : Fin 20, (d₀ / 2) * (nt : ℝ) * p ≤ ((V a).filter (F₀.Adj u)).card
  have hV₂₁_sub : V₂₁ ⊆ W_raw := Finset.filter_subset _ _
  -- Bound #(W_raw \ V₂₁)
  have hDel_card : (#(W_raw \ V₂₁) : ℝ) ≤ (d₀ / 40) * (#W_raw : ℝ) := by
    have hcov : W_raw \ V₂₁ ⊆ Bad_all ∪
        Finset.univ.biUnion (fun i : Fin s₀ =>
          Finset.univ.biUnion (fun a : Fin 20 =>
            (U_rest i).filter fun u => ((V a).filter (F₀.Adj u)).card < (d₀ / 2) * (nt : ℝ) * p)) := by
      intro u hu
      obtain ⟨huW, huNot⟩ := Finset.mem_sdiff.mp hu
      simp only [V₂₁, Finset.mem_filter, not_and, not_forall, not_le] at huNot
      by_cases hbad : u ∈ Bad_all
      · exact Finset.mem_union_left _ hbad
      · obtain ⟨a, ha⟩ := huNot huW hbad
        obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huW
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hui, ha⟩⟩⟩)
    have h1 : #(W_raw \ V₂₁) ≤ #Bad_all +
        ∑ i : Fin s₀, ∑ a : Fin 20,
          #((U_rest i).filter fun u => ((V a).filter (F₀.Adj u)).card < (d₀ / 2) * (nt : ℝ) * p) := by
      calc #(W_raw \ V₂₁) ≤ #Bad_all + #(Finset.univ.biUnion (fun i : Fin s₀ =>
              Finset.univ.biUnion (fun a : Fin 20 =>
                (U_rest i).filter fun u => ((V a).filter (F₀.Adj u)).card < (d₀ / 2) * (nt : ℝ) * p))) :=
            le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
        _ ≤ #Bad_all + ∑ i : Fin s₀, #(Finset.univ.biUnion (fun a : Fin 20 =>
              (U_rest i).filter fun u => ((V a).filter (F₀.Adj u)).card < (d₀ / 2) * (nt : ℝ) * p)) :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le) _
    have h1r : (#(W_raw \ V₂₁) : ℝ) ≤ (#Bad_all : ℝ) +
        ∑ i : Fin s₀, ∑ a : Fin 20,
          (#((U_rest i).filter fun u => ((V a).filter (F₀.Adj u)).card < (d₀ / 2) * (nt : ℝ) * p) : ℝ) := by
      exact_mod_cast h1
    have hterm : ∀ (i : Fin s₀) (a : Fin 20),
        (#((U_rest i).filter fun u => ((V a).filter (F₀.Adj u)).card < (d₀ / 2) * (nt : ℝ) * p) : ℝ) ≤ ε * m₁ := by
      intro i a
      have hne' : (⟨20 + i.1, by omega⟩ : Fin (20 + s₀)) ≠ ⟨a.1, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hreg_ia := hUreg _ _ hne'
      have hdens_ia := hUdense _ _ hne'
      have hVa_sz : ε * #(U20 a) ≤ #(V a) := by
        rw [hU20_sz a, (hVprops a).2.2]
        have : ε ≤ 9 / 10 := by linarith
        exact le_trans (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)) hnt_ge
      have hsub_f : (U_rest i).filter (fun u => ((V a).filter (F₀.Adj u)).card < (d₀ / 2) * (nt : ℝ) * p) ⊆
          (U_rest i).filter (fun u => ((V a).filter (F₀.Adj u)).card < (d₀ - 2 * ε) * #(V a) * p) := by
        intro u hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨hu1, ?_⟩
        rw [(hVprops a).2.2]
        have : d₀ / 2 ≤ d₀ - 2 * ε := by linarith
        have hmul : (d₀ / 2) * (nt : ℝ) * p ≤ (d₀ - 2 * ε) * (nt : ℝ) * p := by
          calc (d₀ / 2) * (nt : ℝ) * p = (d₀ / 2) * ((nt : ℝ) * p) := by ring
            _ ≤ (d₀ - 2 * ε) * ((nt : ℝ) * p) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = (d₀ - 2 * ε) * (nt : ℝ) * p := by ring
        linarith
      have hcard_le : (#((U_rest i).filter fun u => ((V a).filter (F₀.Adj u)).card < (d₀ / 2) * (nt : ℝ) * p) : ℝ) ≤
          (#((U_rest i).filter fun u => ((V a).filter (F₀.Adj u)).card < (d₀ - 2 * ε) * #(V a) * p) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_f
      have hlow_c := reg_low_deg_card F₀ hp hε hreg_ia (hVprops a).1 hVa_sz hdens_ia (by rw [hU20_sz]; omega)
      rw [hUsz] at hlow_c
      exact le_trans hcard_le hlow_c
    have hsum_le : ∑ i : Fin s₀, ∑ a : Fin 20,
        (#((U_rest i).filter fun u => ((V a).filter (F₀.Adj u)).card < (d₀ / 2) * (nt : ℝ) * p) : ℝ) ≤
        (s₀ : ℝ) * (20 * (ε * m₁)) := by
      calc _ ≤ ∑ _i : Fin s₀, ∑ _a : Fin 20, (ε * m₁) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hterm i a
        _ = (s₀ : ℝ) * (20 * (ε * m₁)) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hs₀_ge1 : (1 : ℝ) ≤ (s₀ : ℝ) := by
      have : 0 < 10 / d₀ := by positivity
      linarith
    have hBad_s₀ : (#Bad_all : ℝ) ≤ (d₀ / 500) * ((s₀ : ℝ) * m₁) := by
      calc (#Bad_all : ℝ) ≤ (d₀ / 500) * m₁ := hBad_all_card
        _ = (d₀ / 500) * (1 * m₁) := by ring
        _ ≤ (d₀ / 500) * ((s₀ : ℝ) * m₁) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hs₀_ge1 (Nat.cast_nonneg _)
    have hWraw_r : (#W_raw : ℝ) = (s₀ : ℝ) * m₁ := by rw [hWraw_card]; push_cast; ring
    rw [hWraw_r]
    have h20ε : 20 * ε ≤ d₀ / 50 := by linarith
    have hmul : (s₀ : ℝ) * (20 * (ε * m₁)) ≤ (d₀ / 50) * ((s₀ : ℝ) * m₁) := by
      calc (s₀ : ℝ) * (20 * (ε * m₁)) = (20 * ε) * ((s₀ : ℝ) * m₁) := by ring
        _ ≤ (d₀ / 50) * ((s₀ : ℝ) * m₁) := mul_le_mul_of_nonneg_right h20ε (by positivity)
    linarith
  have hs₀_ge10 : (1002 : ℝ) ≤ (s₀ : ℝ) := by
    have : (1000 : ℝ) ≤ 10 / d₀ := by
      rw [le_div_iff₀ hd₀]; linarith
    linarith
  have hWraw_r : (#W_raw : ℝ) = (s₀ : ℝ) * m₁ := by rw [hWraw_card]; push_cast; ring
  have hV₂₁_sz : αr * (N : ℝ) ≤ #V₂₁ := by
    have hsdiff : #(W_raw \ V₂₁) + #V₂₁ = #W_raw := Finset.card_sdiff_add_card_eq_card hV₂₁_sub
    have hsdiff_r : (#(W_raw \ V₂₁) : ℝ) + (#V₂₁ : ℝ) = (#W_raw : ℝ) := by exact_mod_cast hsdiff
    have hhalf : (1 / 2 : ℝ) * (#W_raw : ℝ) ≤ (#V₂₁ : ℝ) := by
      have : d₀ / 40 ≤ 1 / 2 := by linarith
      have : (d₀ / 40) * (#W_raw : ℝ) ≤ (1 / 2) * (#W_raw : ℝ) := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      linarith
    have hm1_le_W : (m₁ : ℝ) ≤ (#W_raw : ℝ) := by
      rw [hWraw_r]
      calc (m₁ : ℝ) = 1 * m₁ := (one_mul _).symm
        _ ≤ (s₀ : ℝ) * m₁ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  -- Edge density bound on V₂₁: (1 - 3 * d₀) * eCount Γ V₂₁ V₂₁ ≤ eCount F₀ V₂₁ V₂₁
  have hΓ_Wraw_ge : (s₀ : ℝ) * ((s₀ : ℝ) - 1) * (3 / 4) * (m₁ : ℝ) ^ 2 * p ≤ eCount Γ W_raw W_raw := by
    rw [eCount_biUnion_left Γ Finset.univ U_rest hUrest_disj W_raw]
    have hstep : ∀ i : Fin s₀, eCount Γ (U_rest i) W_raw = ∑ j : Fin s₀, eCount Γ (U_rest i) (U_rest j) :=
      fun i => eCount_biUnion_right Γ (U_rest i) Finset.univ U_rest hUrest_disj
    simp_rw [hstep]
    have hlow_ij : ∀ i j : Fin s₀,
        (if i ≠ j then (3 / 4 : ℝ) * (m₁ : ℝ) ^ 2 * p else 0) ≤ eCount Γ (U_rest i) (U_rest j) := by
      intro i j
      split_ifs with hne
      · have hdisj := hUrest_disj (Finset.mem_univ i) (Finset.mem_univ j) hne
        have hgi : αr * (N : ℝ) ≤ #(U_rest i) := by rw [hUsz]; linarith
        have hgj : αr * (N : ℝ) ≤ #(U_rest j) := by rw [hUsz]; linarith
        have hl := hlow (U_rest i) (U_rest j) hdisj hgi hgj
        unfold sDens at hl
        rw [hUsz, hUsz] at hl
        have hden : (0 : ℝ) < (m₁ : ℝ) * (m₁ : ℝ) * p := by positivity
        have h1 := (le_div_iff₀ hden).mp hl
        linarith
      · exact eCount_nonneg Γ _ _
    have hsum_ge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hlow_ij i j
    have hoff : ∑ i : Fin s₀, ∑ j : Fin s₀, (if i ≠ j then (3 / 4 : ℝ) * (m₁ : ℝ) ^ 2 * p else 0) =
        (s₀ : ℝ) * ((s₀ : ℝ) - 1) * (3 / 4) * (m₁ : ℝ) ^ 2 * p := by
      have h1 : ∀ i : Fin s₀, ∑ j : Fin s₀, (if i ≠ j then (3 / 4 : ℝ) * (m₁ : ℝ) ^ 2 * p else 0) =
          ((s₀ - 1 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (m₁ : ℝ) ^ 2 * p) := by
        intro i
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : #(Finset.univ.filter fun j : Fin s₀ => i ≠ j) = s₀ - 1 := by
          have hEq : (Finset.univ.filter fun j : Fin s₀ => i ≠ j) = Finset.univ.erase i := by
            ext j; simp [ne_comm]
          rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [hc]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs1 : 1 ≤ s₀ := by
        have : (1 : ℝ) ≤ (s₀ : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hs1, Nat.cast_one]
      ring
    linarith
  have hF₁_Wraw_le : eCount F₁ W_raw W_raw ≤
      (s₀ : ℝ) * (3 / 2) * (m₁ : ℝ) ^ 2 * p + (s₀ : ℝ) * ((s₀ : ℝ) - 1) * d₀ * (m₁ : ℝ) ^ 2 * p := by
    rw [eCount_biUnion_left F₁ Finset.univ U_rest hUrest_disj W_raw]
    have hstep : ∀ i : Fin s₀, eCount F₁ (U_rest i) W_raw = ∑ j : Fin s₀, eCount F₁ (U_rest i) (U_rest j) :=
      fun i => eCount_biUnion_right F₁ (U_rest i) Finset.univ U_rest hUrest_disj
    simp_rw [hstep]
    have hm1_K : K₀ / p ≤ (m₁ : ℝ) := by
      have h1 : c * (N : ℝ) ≤ αr * (N : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    have hterm : ∀ i j : Fin s₀, eCount F₁ (U_rest i) (U_rest j) ≤
        if i = j then (3 / 2 : ℝ) * (m₁ : ℝ) ^ 2 * p else d₀ * (m₁ : ℝ) ^ 2 * p := by
      intro i j
      split_ifs with heq
      · subst heq
        have h1 := hF₁_le_Γ (U_rest i) (U_rest i)
        have h2 := hup (U_rest i) (U_rest i) (by rw [hUsz]; exact hm1_K) (by rw [hUsz]; exact hm1_K)
        unfold sDens at h2; rw [hUsz] at h2
        have hden : (0 : ℝ) < (m₁ : ℝ) * (m₁ : ℝ) * p := by positivity
        have h3 := (div_le_iff₀ hden).mp h2
        linarith
      · have hne' : (⟨20 + i.1, by omega⟩ : Fin (20 + s₀)) ≠ ⟨20 + j.1, by omega⟩ :=
          fun h => heq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hlt := hUlight _ _ hne'
        unfold sDens at hlt; rw [hUsz, hUsz] at hlt
        have hden : (0 : ℝ) < (m₁ : ℝ) * (m₁ : ℝ) * p := by positivity
        have h3 := (div_lt_iff₀ hden).mp hlt
        linarith
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm i j
    have heval : ∑ i : Fin s₀, ∑ j : Fin s₀,
        (if i = j then (3 / 2 : ℝ) * (m₁ : ℝ) ^ 2 * p else d₀ * (m₁ : ℝ) ^ 2 * p) =
        (s₀ : ℝ) * (3 / 2) * (m₁ : ℝ) ^ 2 * p + (s₀ : ℝ) * ((s₀ : ℝ) - 1) * d₀ * (m₁ : ℝ) ^ 2 * p := by
      have h1 : ∀ i : Fin s₀, ∑ j : Fin s₀,
          (if i = j then (3 / 2 : ℝ) * (m₁ : ℝ) ^ 2 * p else d₀ * (m₁ : ℝ) ^ 2 * p) =
          (3 / 2 : ℝ) * (m₁ : ℝ) ^ 2 * p + ((s₀ - 1 : ℕ) : ℝ) * (d₀ * (m₁ : ℝ) ^ 2 * p) := by
        intro i
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hc1 : #(Finset.univ.filter fun j : Fin s₀ => i = j) = 1 := by
          have : (Finset.univ.filter fun j : Fin s₀ => i = j) = {i} := by ext j; simp [eq_comm]
          rw [this, Finset.card_singleton]
        have hc2 : #(Finset.univ.filter fun j : Fin s₀ => ¬ i = j) = s₀ - 1 := by
          have : (Finset.univ.filter fun j : Fin s₀ => ¬ i = j) = Finset.univ.erase i := by ext j; simp [ne_comm]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [hc1, hc2, Nat.cast_one, one_mul]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs1 : 1 ≤ s₀ := by
        have : (1 : ℝ) ≤ (s₀ : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub hs1, Nat.cast_one]
      ring
    linarith
  have hF₁_ratio : eCount F₁ W_raw W_raw ≤ 2 * d₀ * eCount Γ W_raw W_raw := by
    have h1 : (3 / 2 : ℝ) ≤ (d₀ / 6) * ((s₀ : ℝ) - 1) := by
      have : 10 / d₀ ≤ (s₀ : ℝ) - 1 := by linarith
      have hmul : 10 ≤ d₀ * ((s₀ : ℝ) - 1) := (div_le_iff₀ hd₀).mp this |>.trans_eq (mul_comm _ _)
      linarith
    have h2 : (s₀ : ℝ) * (3 / 2) * (m₁ : ℝ) ^ 2 * p + (s₀ : ℝ) * ((s₀ : ℝ) - 1) * d₀ * (m₁ : ℝ) ^ 2 * p ≤
        2 * d₀ * ((s₀ : ℝ) * ((s₀ : ℝ) - 1) * (3 / 4) * (m₁ : ℝ) ^ 2 * p) := by
      have hfac : (3 / 2 : ℝ) + ((s₀ : ℝ) - 1) * d₀ ≤ 2 * d₀ * (((s₀ : ℝ) - 1) * (3 / 4)) := by linarith
      have hL : (s₀ : ℝ) * (3 / 2) * (m₁ : ℝ) ^ 2 * p + (s₀ : ℝ) * ((s₀ : ℝ) - 1) * d₀ * (m₁ : ℝ) ^ 2 * p =
          ((3 / 2 : ℝ) + ((s₀ : ℝ) - 1) * d₀) * ((s₀ : ℝ) * (m₁ : ℝ) ^ 2 * p) := by ring
      have hR : 2 * d₀ * ((s₀ : ℝ) * ((s₀ : ℝ) - 1) * (3 / 4) * (m₁ : ℝ) ^ 2 * p) =
          (2 * d₀ * (((s₀ : ℝ) - 1) * (3 / 4))) * ((s₀ : ℝ) * (m₁ : ℝ) ^ 2 * p) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_right hfac (by positivity)
    have h3 : 2 * d₀ * ((s₀ : ℝ) * ((s₀ : ℝ) - 1) * (3 / 4) * (m₁ : ℝ) ^ 2 * p) ≤
        2 * d₀ * eCount Γ W_raw W_raw := mul_le_mul_of_nonneg_left hΓ_Wraw_ge (by positivity)
    linarith
  have hΓ_V21_ge : (9 / 10 : ℝ) * eCount Γ W_raw W_raw ≤ eCount Γ V₂₁ V₂₁ := by
    have hsplit : eCount Γ W_raw W_raw =
        eCount Γ V₂₁ V₂₁ + eCount Γ (W_raw \ V₂₁) W_raw + eCount Γ V₂₁ (W_raw \ V₂₁) := by
      have h1 := eCount_sdiff_add_left Γ hV₂₁_sub W_raw
      have h2 := eCount_sdiff_add_right Γ V₂₁ hV₂₁_sub
      linarith
    have hmono2 : eCount Γ V₂₁ (W_raw \ V₂₁) ≤ eCount Γ W_raw (W_raw \ V₂₁) :=
      eCount_mono Γ hV₂₁_sub Finset.Subset.rfl
    rw [eCount_comm Γ (W_raw \ V₂₁) W_raw] at hsplit
    have hW_K : K₀ / p ≤ (#W_raw : ℝ) := by
      have h1 : c * (N : ℝ) ≤ αr * (N : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have h2 : (m₁ : ℝ) ≤ (#W_raw : ℝ) := by
        rw [hWraw_r]
        calc (m₁ : ℝ) = 1 * m₁ := (one_mul _).symm
          _ ≤ (s₀ : ℝ) * m₁ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    have hM_ge : K₀ / p + 1 ≤ (d₀ / 30) * (#W_raw : ℝ) := by
      have h1 : c * (N : ℝ) ≤ (d₀ * αr / 100) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hc_dα (Nat.cast_nonneg _)
      have h2 : (d₀ * αr / 100) * (N : ℝ) ≤ (d₀ / 30) * (m₁ : ℝ) := by
        calc (d₀ * αr / 100) * (N : ℝ) = (d₀ / 200) * (2 * αr * (N : ℝ)) := by ring
          _ ≤ (d₀ / 200) * (m₁ : ℝ) := mul_le_mul_of_nonneg_left hm₁_ge (by positivity)
          _ ≤ (d₀ / 30) * (m₁ : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have h3 : (m₁ : ℝ) ≤ (#W_raw : ℝ) := by
        rw [hWraw_r]
        calc (m₁ : ℝ) = 1 * m₁ := (one_mul _).symm
          _ ≤ (s₀ : ℝ) * m₁ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have h4 : (d₀ / 30) * (m₁ : ℝ) ≤ (d₀ / 30) * (#W_raw : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have hM_le : (d₀ / 30) * (#W_raw : ℝ) ≤ (N : ℝ) := by
      have hWN : (#W_raw : ℝ) ≤ (N : ℝ) := by
        have : #W_raw ≤ Fintype.card (Fin N) := Finset.card_le_univ W_raw
        rw [Fintype.card_fin] at this; exact_mod_cast this
      have : d₀ / 30 ≤ 1 := by linarith
      calc (d₀ / 30) * (#W_raw : ℝ) ≤ 1 * (#W_raw : ℝ) := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
        _ = (#W_raw : ℝ) := one_mul _
        _ ≤ (N : ℝ) := hWN
    have hDel_leM : (#(W_raw \ V₂₁) : ℝ) ≤ (d₀ / 30) * (#W_raw : ℝ) := by
      have : d₀ / 40 ≤ d₀ / 30 := by linarith
      exact le_trans hDel_card (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))
    have hpad := upper_unif_pad hp hK₀ hup W_raw (W_raw \ V₂₁) hW_K hDel_leM hM_ge hM_le
    have hΓ_half : (1 / 2 : ℝ) * (#W_raw : ℝ) ^ 2 * p ≤ eCount Γ W_raw W_raw := by
      have h1 : (2 / 3 : ℝ) * (s₀ : ℝ) ≤ (s₀ : ℝ) - 1 := by linarith
      have h2 : (1 / 2 : ℝ) * (#W_raw : ℝ) ^ 2 * p ≤ (s₀ : ℝ) * ((s₀ : ℝ) - 1) * (3 / 4) * (m₁ : ℝ) ^ 2 * p := by
        rw [hWraw_r]
        have hL : (1 / 2 : ℝ) * ((s₀ : ℝ) * (m₁ : ℝ)) ^ 2 * p =
            ((2 / 3 : ℝ) * (s₀ : ℝ)) * ((s₀ : ℝ) * (3 / 4) * (m₁ : ℝ) ^ 2 * p) := by ring
        have hR : (s₀ : ℝ) * ((s₀ : ℝ) - 1) * (3 / 4) * (m₁ : ℝ) ^ 2 * p =
            ((s₀ : ℝ) - 1) * ((s₀ : ℝ) * (3 / 4) * (m₁ : ℝ) ^ 2 * p) := by ring
        rw [hL, hR]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    have hloss : 2 * eCount Γ W_raw (W_raw \ V₂₁) ≤ (1 / 10 : ℝ) * eCount Γ W_raw W_raw := by
      have h1 : 2 * ((3 / 2) * (#W_raw : ℝ) * ((d₀ / 30) * (#W_raw : ℝ)) * p) =
          (d₀ / 10) * (#W_raw : ℝ) ^ 2 * p := by ring
      have h2 : (d₀ / 10) * (#W_raw : ℝ) ^ 2 * p ≤ (1 / 10 : ℝ) * ((1 / 2 : ℝ) * (#W_raw : ℝ) ^ 2 * p) := by
        have : d₀ / 10 ≤ 1 / 20 := by linarith only [hd₀_le]
        calc (d₀ / 10) * (#W_raw : ℝ) ^ 2 * p = (d₀ / 10) * ((#W_raw : ℝ) ^ 2 * p) := by ring
          _ ≤ (1 / 20 : ℝ) * ((#W_raw : ℝ) ^ 2 * p) := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg _) hp.le)
          _ = (1 / 10 : ℝ) * ((1 / 2 : ℝ) * (#W_raw : ℝ) ^ 2 * p) := by ring
      linarith only [hpad, h1, h2, hΓ_half]
    linarith only [hsplit, hmono2, hloss]
  have hF₀_dense : (1 - 3 * d₀) * eCount Γ V₂₁ V₂₁ ≤ eCount F₀ V₂₁ V₂₁ := by
    have h1 : eCount F₁ V₂₁ V₂₁ ≤ eCount F₁ W_raw W_raw := eCount_mono F₁ hV₂₁_sub hV₂₁_sub
    have h2 : eCount F₁ V₂₁ V₂₁ ≤ 3 * d₀ * eCount Γ V₂₁ V₂₁ := by
      have hW_le : eCount Γ W_raw W_raw ≤ (10 / 9 : ℝ) * eCount Γ V₂₁ V₂₁ := by linarith only [hΓ_V21_ge]
      have h3 : 2 * d₀ * eCount Γ W_raw W_raw ≤ 2 * d₀ * ((10 / 9 : ℝ) * eCount Γ V₂₁ V₂₁) :=
        mul_le_mul_of_nonneg_left hW_le (mul_nonneg (by norm_num) hd₀.le)
      have h4 : (20 / 9 : ℝ) * d₀ ≤ 3 * d₀ := by linarith only [hd₀]
      have h5 : (20 / 9 : ℝ) * d₀ * eCount Γ V₂₁ V₂₁ ≤ 3 * d₀ * eCount Γ V₂₁ V₂₁ :=
        mul_le_mul_of_nonneg_right h4 (eCount_nonneg Γ _ _)
      linarith only [h1, hF₁_ratio, h3, h5]
    have hadd := hF₀_add V₂₁ V₂₁
    linarith only [h2, hadd]
  -- Embed Hb into V₂₁ via hEmb and apply H1 edge-robustness
  obtain ⟨φ, _hφ_le, hφ_W, hφ_edges⟩ := hEmb V₂₁ hV₂₁_sz F₀ hF₀_le_Γ hF₀_dense
  set W_φ := Finset.univ.filter (φ · ∈ V₂₁)
  have hF'_edges : (1 - 4 * d₀) * (Hb.edgeSet.ncard : ℝ) ≤ ((Hb ⊓ F₀.comap φ).edgeSet.ncard : ℝ) := by
    rw [eCount_univ_eq_two_mul_edgeSet_ncard, eCount_univ_eq_two_mul_edgeSet_ncard] at hφ_edges
    linarith
  have hP1 : ∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * (N : ℝ) →
      T.IsTree → T.maxDegree ≤ 400 * ℓ →
      ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁,
        ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F₀.Adj (ψ x).1 (ψ y).1 := by
    intro m T hm1 hm_le hT hTdeg
    obtain ⟨ψ₀, hψ₀⟩ := hHb_rob W_φ hφ_W (Hb ⊓ F₀.comap φ) inf_le_left hF'_edges
      m T hm1 (le_trans hm_le hc_cH) hT hTdeg
    refine ⟨⟨fun x => ⟨φ (ψ₀ x).1, (Finset.mem_filter.mp (ψ₀ x).2).2⟩, ?_⟩, ?_⟩
    · intro x y hxy
      have h1 : φ (ψ₀ x).1 = φ (ψ₀ y).1 := congrArg Subtype.val hxy
      exact ψ₀.injective (Subtype.ext (φ.injective h1))
    · intro x y hxy
      exact (hψ₀ x y hxy).2
  -- Assemble final output
  have hV_no_Bad : ∀ a b c, b ≠ c → Disjoint (V a) (Bad b c) := by
    intro a b c hne
    have hsub : Bad b c ⊆ Bad_all := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨(b, c), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      rw [if_pos hne]; exact hx
    exact Disjoint.mono_right hsub (hVprops a).2.1
  have h21_no_Bad : ∀ b c, b ≠ c → Disjoint V₂₁ (Bad b c) := by
    intro b c hne
    rw [Finset.disjoint_left]
    intro u hu huB
    have hnot : u ∉ Bad_all := (Finset.mem_filter.mp hu).2.1
    apply hnot
    refine Finset.mem_biUnion.mpr ⟨(b, c), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    rw [if_pos hne]; exact huB
  exact assemble_host_output hR hF₀_col hp hd₀ hε₃
    hαr hc hc_c₀ hc_αr hc_dα hK₀ hm₁_ge hnt_ge hnt_le hK_pad hcN_le hNp2 hNp
    hup hCyc U20 V Bad V₂₁ hU20_disj hU20_sz (fun a => (hVprops a).1)
    (fun a => (hVprops a).2.2) (fun a => Disjoint.mono_right hV₂₁_sub (hWraw_disj_U20 a))
    hV₂₁_sz hBad_prop hV_no_Bad h21_no_Bad hVdeg
    (fun u hu a => (Finset.mem_filter.mp hu).2.2 a) hP1

private lemma case_mixed {N ℓ m₁ Kb : ℕ} {Γ R : SimpleGraph (Fin N)}
    {Hb : SimpleGraph (Fin (N / Kb))}
    {p d₀ c_H ε ε₂ ε₃ αr c c₀ K₀ : ℝ}
    (hR : R ≤ Γ)
    (hp : 0 < p) (hd₀ : 0 < d₀) (hd₀_le : d₀ ≤ 1 / 100)
    (hε : 0 < ε) (hε_le2 : ε ≤ ε₂) (hε_d : ε ≤ d₀ / 1000) (hε_small : ε ≤ 1 / 40000)
    (hε₃ : 0 < ε₃) (_hε₃_le : ε₃ ≤ d₀ / 1000)
    (hαr : 0 < αr) (hc : 0 < c) (hc_c₀ : c ≤ c₀) (hc_αr : c ≤ αr / 4) (hc_dα : c ≤ d₀ * αr / 100)
    (hc_cH : c * (N : ℝ) ≤ c_H * ((N / Kb : ℕ) : ℝ))
    (hK₀ : 0 < K₀)
    (hm₁_ge : 2 * αr * (N : ℝ) ≤ m₁) (hm₁_big : 100000 ≤ m₁)
    (hK_pad : K₀ / p + 1 ≤ c * (N : ℝ)) (hcN_le : c * (N : ℝ) ≤ N)
    (hNp2 : 12 * K₀ / (d₀ * αr) ≤ (N : ℝ) * p ^ 2)
    (hNp : 20 ≤ d₀ * αr * (N : ℝ) * p)
    (hup : ∀ U W : Finset (Fin N), K₀ / p ≤ #U → K₀ / p ≤ #W → sDens Γ p U W ≤ 3 / 2)
    (hEmb : ∀ W : Finset (Fin N), αr * (N : ℝ) ≤ #W → ∀ F ≤ Γ, (1 - 3 * d₀) * eCount Γ W W ≤ eCount F W W →
      ∃ φ : Fin (N / Kb) ↪ Fin N, Hb ≤ Γ.comap φ ∧
        (99 / 100 : ℝ) * ((N / Kb : ℕ) : ℝ) ≤ #(Finset.univ.filter (φ · ∈ W)) ∧
        (1 - 4 * d₀) * eCount Hb Finset.univ Finset.univ ≤ eCount (Hb ⊓ F.comap φ) Finset.univ Finset.univ)
    (hGKRS : ∀ F ≤ Γ, ∀ A B : Finset (Fin N), Disjoint A B → αr * (N : ℝ) ≤ #A → αr * (N : ℝ) ≤ #B →
      d₀ / 4 ≤ sDens F p A B → isSparseReg F p ε₂ A B →
      ∃ Bad : Finset (Fin N), (#Bad : ℝ) ≤ d₀ * αr * (N : ℝ) / 100000 ∧
        ∀ x ∉ Bad ∪ A ∪ B, ∀ y ∉ Bad ∪ A ∪ B,
        ∀ S₁ ⊆ A.filter (F.Adj x), ∀ S₂ ⊆ B.filter (F.Adj y),
          ε₃ * #A * p ≤ #S₁ → ε₃ * #B * p ≤ #S₂ → d₀ / 16 ≤ sDens F p S₁ S₂)
    (hCyc : ∀ F ≤ Γ, ∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c₀ * (N : ℝ) →
      ∀ (u : Fin L → Fin N) (S : Fin L → Finset (Fin N)),
        (∀ x, #(Finset.univ.filter (u · = x)) ≤ 3) →
        (∀ r, Disjoint (S r) (S (r + 1)) ∧ (∀ v ∈ S r, F.Adj (u r) v) ∧
          d₀ * αr * (N : ℝ) * p / 100 ≤ #(S r)) →
        (∀ r, ∀ A ⊆ S r, ∀ B ⊆ S (r + 1),
          (100 * ε₃ / d₀) * #(S r) ≤ #A → (100 * ε₃ / d₀) * #(S (r + 1)) ≤ #B →
          d₀ / 16 ≤ sDens F p A B) →
        ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F.Adj (f r) (f (r + 1)))
    (hHb_ram : ∀ (W : Finset (Fin (N / Kb))), (99 / 100 : ℝ) * ((N / Kb : ℕ) : ℝ) ≤ #W →
      ∀ R' ≤ Hb,
        (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c_H * ((N / Kb : ℕ) : ℝ) →
          T.IsTree → T.maxDegree ≤ 400 * ℓ →
          ∃ ψ : Fin m × Fin (400 * ℓ) ↪ W,
            ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → R'.Adj (ψ x).1 (ψ y).1) ∨
        (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c_H * ((N / Kb : ℕ) : ℝ) →
          T.IsTree → T.maxDegree ≤ 400 * ℓ →
          ∃ ψ : Fin m × Fin (400 * ℓ) ↪ W,
            ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → (Hb \ R').Adj (ψ x).1 (ψ y).1))
    (U : Fin 21 → Finset (Fin N))
    (hUdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hUsz : ∀ i, #(U i) = m₁)
    (hUregR : ∀ i j, i ≠ j → isSparseReg R p ε (U i) (U j) ∧ d₀ ≤ sDens R p (U i) (U j))
    (hUregB : ∀ i j, i ≠ j → isSparseReg (Γ \ R) p ε (U i) (U j) ∧ d₀ ≤ sDens (Γ \ R) p (U i) (U j)) :
    open scoped Classical in
    ∃ (F₀' : SimpleGraph (Fin N)) (V' : Fin 10 → Fin 2 → Finset (Fin N)) (V₂₁' : Finset (Fin N))
      (nt' : ℕ) (p' d' K₀' : ℝ),
      (F₀' ≤ R ∨ F₀' ≤ Γ \ R) ∧ 0 < p' ∧ 0 < d' ∧ 0 < K₀' ∧
      16 * c * N * p' < nt' * d' ∧ 3 * K₀' / p' ≤ nt' * d' / 4 ∧ 1 ≤ nt' * d' / 20 ∧
      2 * c * N ≤ V₂₁'.card ∧ (∀ a b, (V' a b).card = nt' ∧ Disjoint (V' a b) V₂₁') ∧
      (∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (V' a₁ b₁) (V' a₂ b₂)) ∧
      (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * N →
        T.IsTree → T.maxDegree ≤ 400 * ℓ →
        ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁',
          ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F₀'.Adj (ψ x).1 (ψ y).1) ∧
      (∀ u a b, (u ∈ V₂₁' ∨ ∃ a' b', a' ≠ a ∧ u ∈ V' a' b') →
        nt' * d' / 2 ≤ ((V' a b).filter (F₀'.Adj u)).card) ∧
      (∀ U' X' : Finset (Fin N), K₀' / p' ≤ U'.card → (X'.card : ℝ) ≤ c * N →
        Disjoint X' V₂₁' →
        ((U' ×ˢ X').filter (fun e => F₀'.Adj e.1 e.2)).card ≤ 4 * U'.card * (c * N) * p') ∧
      (∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c * N →
        ∀ (col : Fin L → Fin 10) (bit : Fin L → Fin 2) (u : Fin L → Fin N)
          (S : Fin L → Finset (Fin N)),
          (∀ r, col r ≠ col (r + 1)) →
          (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
          (∀ r, u r ∈ V₂₁' ∨ ∃ a' b', a' ≠ col r ∧ a' ≠ col (r + 1) ∧ a' ≠ col (r - 1) ∧ u r ∈ V' a' b') →
          (∀ r, S r ⊆ (V' (col r) (bit r)).filter (F₀'.Adj (u r)) ∧ nt' * d' / 20 ≤ (S r).card) →
          ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀'.Adj (f r) (f (r + 1))) := by
  classical
  have hB_le_Γ : Γ \ R ≤ Γ := fun _ _ h => by rw [SimpleGraph.sdiff_adj] at h; exact h.1
  set U20 : Fin 20 → Finset (Fin N) := fun a => U ⟨a.1, by omega⟩
  set U20_last := U ⟨20, by omega⟩
  have hU20_disj : ∀ a b : Fin 20, a ≠ b → Disjoint (U20 a) (U20 b) := fun a b hne =>
    hUdisj _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
  have hU20_sz : ∀ a, #(U20 a) = m₁ := fun a => hUsz _
  have hU20_regR : ∀ a b : Fin 20, a ≠ b → isSparseReg R p ε (U20 a) (U20 b) ∧ d₀ ≤ sDens R p (U20 a) (U20 b) :=
    fun a b hne => hUregR _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
  have hU20_regB : ∀ a b : Fin 20, a ≠ b → isSparseReg (Γ \ R) p ε (U20 a) (U20 b) ∧ d₀ ≤ sDens (Γ \ R) p (U20 a) (U20 b) :=
    fun a b hne => hUregB _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
  -- Extract GKRS Bad sets for R and B
  have hBad_extract : ∀ (F : SimpleGraph (Fin N)), F ≤ Γ →
      (∀ a b : Fin 20, a ≠ b → isSparseReg F p ε (U20 a) (U20 b) ∧ d₀ ≤ sDens F p (U20 a) (U20 b)) →
      ∃ (Bad : Fin 20 → Fin 20 → Finset (Fin N)),
        (#((Finset.univ ×ˢ Finset.univ).biUnion fun ab : Fin 20 × Fin 20 => if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅) : ℝ) ≤ (d₀ / 500) * (m₁ : ℝ) ∧
        (∀ a b : Fin 20, a ≠ b →
          ∀ x ∉ Bad a b ∪ U20 a ∪ U20 b, ∀ y ∉ Bad a b ∪ U20 a ∪ U20 b,
          ∀ S₁ ⊆ (U20 a).filter (F.Adj x), ∀ S₂ ⊆ (U20 b).filter (F.Adj y),
            ε₃ * #(U20 a) * p ≤ #S₁ → ε₃ * #(U20 b) * p ≤ #S₂ → d₀ / 16 ≤ sDens F p S₁ S₂) := by
    intro F hF hFreg
    have hex : ∀ a b : Fin 20, ∃ Bad : Finset (Fin N),
        (#Bad : ℝ) ≤ d₀ * αr * (N : ℝ) / 100000 ∧
        (a ≠ b → ∀ x ∉ Bad ∪ U20 a ∪ U20 b, ∀ y ∉ Bad ∪ U20 a ∪ U20 b,
          ∀ S₁ ⊆ (U20 a).filter (F.Adj x), ∀ S₂ ⊆ (U20 b).filter (F.Adj y),
            ε₃ * #(U20 a) * p ≤ #S₁ → ε₃ * #(U20 b) * p ≤ #S₂ → d₀ / 16 ≤ sDens F p S₁ S₂) := by
      intro a b
      by_cases hne : a ≠ b
      · have hreg2 : isSparseReg F p ε₂ (U20 a) (U20 b) := by
          intro A' hA' B' hB' hAsz hBsz
          have h1 := (hFreg a b hne).1 A' hA' B' hB'
            (le_trans (mul_le_mul_of_nonneg_right hε_le2 (Nat.cast_nonneg _)) hAsz)
            (le_trans (mul_le_mul_of_nonneg_right hε_le2 (Nat.cast_nonneg _)) hBsz)
          exact le_trans h1 hε_le2
        obtain ⟨Bad, hBsz, hBprop⟩ := hGKRS F hF (U20 a) (U20 b) (hU20_disj a b hne)
          (by rw [hU20_sz]; linarith) (by rw [hU20_sz]; linarith)
          (by linarith [(hFreg a b hne).2]) hreg2
        exact ⟨Bad, hBsz, fun _ => hBprop⟩
      · exact ⟨∅, by simp; positivity, fun h => absurd h hne⟩
    choose Bad hBsz hBprop using hex
    refine ⟨Bad, ?_, hBprop⟩
    have h1 : #((Finset.univ ×ˢ Finset.univ).biUnion fun ab : Fin 20 × Fin 20 => if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅) ≤
        ∑ ab ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20)), #(if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅) :=
      Finset.card_biUnion_le
    have h1r : (#((Finset.univ ×ˢ Finset.univ).biUnion fun ab : Fin 20 × Fin 20 => if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅) : ℝ) ≤
        ∑ ab ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20)), (#(if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅) : ℝ) := by
      exact_mod_cast h1
    have h2 : ∑ ab ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20)),
        (#(if ab.1 ≠ ab.2 then Bad ab.1 ab.2 else ∅) : ℝ) ≤
        ∑ _ab ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20)), (d₀ * αr * (N : ℝ) / 100000) := by
      apply Finset.sum_le_sum; intro ab _
      split_ifs
      · exact hBsz ab.1 ab.2
      · rw [Finset.card_empty, Nat.cast_zero]
        exact div_nonneg (mul_nonneg (mul_nonneg hd₀.le hαr.le) (Nat.cast_nonneg _)) (by norm_num)
    have hcard_prod : #((Finset.univ ×ˢ Finset.univ : Finset (Fin 20 × Fin 20))) = 400 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hcard_prod, nsmul_eq_mul] at h2
    have h3 : (400 : ℝ) * (d₀ * αr * (N : ℝ) / 100000) ≤ (d₀ / 500) * (m₁ : ℝ) := by
      calc (400 : ℝ) * (d₀ * αr * (N : ℝ) / 100000) = (d₀ / 500) * (2 * αr * (N : ℝ)) := by ring
        _ ≤ (d₀ / 500) * (m₁ : ℝ) := mul_le_mul_of_nonneg_left hm₁_ge (by positivity)
    linarith
  obtain ⟨BadR, hBadR_card, hBadR_prop⟩ := hBad_extract R hR hU20_regR
  obtain ⟨BadB, hBadB_card, hBadB_prop⟩ := hBad_extract (Γ \ R) hB_le_Γ hU20_regB
  set BadR_all := (Finset.univ ×ˢ Finset.univ).biUnion fun ab : Fin 20 × Fin 20 => if ab.1 ≠ ab.2 then BadR ab.1 ab.2 else ∅
  set BadB_all := (Finset.univ ×ˢ Finset.univ).biUnion fun ab : Fin 20 × Fin 20 => if ab.1 ≠ ab.2 then BadB ab.1 ab.2 else ∅
  have hBadR_20 : (#BadR_all : ℝ) ≤ (1 / 20 : ℝ) * m₁ := by
    have : d₀ / 500 ≤ 1 / 20 := by linarith
    exact le_trans hBadR_card (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))
  have hBadB_20 : (#BadB_all : ℝ) ≤ (1 / 20 : ℝ) * m₁ := by
    have : d₀ / 500 ≤ 1 / 20 := by linarith
    exact le_trans hBadB_card (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))
  obtain ⟨ntR, VR, hntR_ge, hntR_le, hVRprops, hVRdeg⟩ :=
    trim_20_clusters R hp hd₀ hε (by linarith) hε_small hm₁_big U20 hU20_sz hU20_regR BadR_all hBadR_20
  obtain ⟨ntB, VB, hntB_ge, hntB_le, hVBprops, hVBdeg⟩ :=
    trim_20_clusters (Γ \ R) hp hd₀ hε (by linarith) hε_small hm₁_big U20 hU20_sz hU20_regB BadB_all hBadB_20
  -- Trim U20_last into V₂₁ good for BOTH R and B
  set V₂₁ := U20_last.filter fun u =>
    u ∉ BadR_all ∧ u ∉ BadB_all ∧
    (∀ a : Fin 20, (d₀ / 2) * (ntR : ℝ) * p ≤ ((VR a).filter (R.Adj u)).card) ∧
    (∀ a : Fin 20, (d₀ / 2) * (ntB : ℝ) * p ≤ ((VB a).filter ((Γ \ R).Adj u)).card)
  have hV₂₁_sub : V₂₁ ⊆ U20_last := Finset.filter_subset _ _
  have hDel_le : (#(U20_last \ V₂₁) : ℝ) ≤ (1 / 2 : ℝ) * (m₁ : ℝ) := by
    have hcov : U20_last \ V₂₁ ⊆ BadR_all ∪ BadB_all ∪
        Finset.univ.biUnion (fun a : Fin 20 => U20_last.filter fun u => ((VR a).filter (R.Adj u)).card < (d₀ / 2) * (ntR : ℝ) * p) ∪
        Finset.univ.biUnion (fun a : Fin 20 => U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ / 2) * (ntB : ℝ) * p) := by
      intro u hu
      obtain ⟨huU, huNot⟩ := Finset.mem_sdiff.mp hu
      simp only [V₂₁, Finset.mem_filter] at huNot
      by_cases h1 : u ∈ BadR_all
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
      · by_cases h2 : u ∈ BadB_all
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
        · by_cases h3 : ∀ a : Fin 20, (d₀ / 2) * (ntR : ℝ) * p ≤ ((VR a).filter (R.Adj u)).card
          · have h4 : ¬ ∀ a : Fin 20, (d₀ / 2) * (ntB : ℝ) * p ≤ ((VB a).filter ((Γ \ R).Adj u)).card :=
              fun h4 => huNot ⟨huU, h1, h2, h3, h4⟩
            push Not at h4; obtain ⟨a, ha⟩ := h4
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨huU, ha⟩⟩)
          · push Not at h3; obtain ⟨a, ha⟩ := h3
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨huU, ha⟩⟩))
    have h1 : #(U20_last \ V₂₁) ≤ #BadR_all + #BadB_all +
        ∑ a : Fin 20, #(U20_last.filter fun u => ((VR a).filter (R.Adj u)).card < (d₀ / 2) * (ntR : ℝ) * p) +
        ∑ a : Fin 20, #(U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ / 2) * (ntB : ℝ) * p) := by
      have hc := Finset.card_le_card hcov
      set BR := Finset.univ.biUnion (fun a : Fin 20 => U20_last.filter fun u => ((VR a).filter (R.Adj u)).card < (d₀ / 2) * (ntR : ℝ) * p)
      set BB := Finset.univ.biUnion (fun a : Fin 20 => U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ / 2) * (ntB : ℝ) * p)
      have hu1 := Finset.card_union_le (BadR_all ∪ BadB_all ∪ BR) BB
      have hu2 := Finset.card_union_le (BadR_all ∪ BadB_all) BR
      have hu3 := Finset.card_union_le BadR_all BadB_all
      have hb1 : #BR ≤ ∑ a : Fin 20, #(U20_last.filter fun u => ((VR a).filter (R.Adj u)).card < (d₀ / 2) * (ntR : ℝ) * p) := Finset.card_biUnion_le
      have hb2 : #BB ≤ ∑ a : Fin 20, #(U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ / 2) * (ntB : ℝ) * p) := Finset.card_biUnion_le
      omega
    have h1r : (#(U20_last \ V₂₁) : ℝ) ≤ (#BadR_all : ℝ) + (#BadB_all : ℝ) +
        (∑ a : Fin 20, (#(U20_last.filter fun u => ((VR a).filter (R.Adj u)).card < (d₀ / 2) * (ntR : ℝ) * p) : ℝ)) +
        (∑ a : Fin 20, (#(U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ / 2) * (ntB : ℝ) * p) : ℝ)) := by
      exact_mod_cast h1
    have hlowR : ∀ a : Fin 20, (#(U20_last.filter fun u => ((VR a).filter (R.Adj u)).card < (d₀ / 2) * (ntR : ℝ) * p) : ℝ) ≤ ε * m₁ := by
      intro a
      have hne' : (⟨20, by omega⟩ : Fin 21) ≠ ⟨a.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hVRsz : ε * #(U20 a) ≤ #(VR a) := by
        rw [hU20_sz a, (hVRprops a).2.2]
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hntR_ge
      have hsub_f : U20_last.filter (fun u => ((VR a).filter (R.Adj u)).card < (d₀ / 2) * (ntR : ℝ) * p) ⊆
          U20_last.filter (fun u => ((VR a).filter (R.Adj u)).card < (d₀ - 2 * ε) * #(VR a) * p) := by
        intro u hu; obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨hu1, ?_⟩; rw [(hVRprops a).2.2]
        have : d₀ / 2 ≤ d₀ - 2 * ε := by linarith only [hε_d, hd₀]
        have hmul : (d₀ / 2) * (ntR : ℝ) * p ≤ (d₀ - 2 * ε) * (ntR : ℝ) * p := by
          calc (d₀ / 2) * (ntR : ℝ) * p = (d₀ / 2) * ((ntR : ℝ) * p) := by ring
            _ ≤ (d₀ - 2 * ε) * ((ntR : ℝ) * p) := mul_le_mul_of_nonneg_right this (mul_nonneg (Nat.cast_nonneg _) hp.le)
            _ = (d₀ - 2 * ε) * (ntR : ℝ) * p := by ring
        linarith only [hu2, hmul]
      have hle : (#(U20_last.filter fun u => ((VR a).filter (R.Adj u)).card < (d₀ / 2) * (ntR : ℝ) * p) : ℝ) ≤
          (#(U20_last.filter fun u => ((VR a).filter (R.Adj u)).card < (d₀ - 2 * ε) * #(VR a) * p) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_f
      have hreg := reg_low_deg_card R hp hε (hUregR _ _ hne').1 (hVRprops a).1 hVRsz (hUregR _ _ hne').2 (by rw [hU20_sz]; omega)
      rw [hUsz] at hreg
      exact le_trans hle hreg
    have hlowB : ∀ a : Fin 20, (#(U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ / 2) * (ntB : ℝ) * p) : ℝ) ≤ ε * m₁ := by
      intro a
      have hne' : (⟨20, by omega⟩ : Fin 21) ≠ ⟨a.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hVBsz : ε * #(U20 a) ≤ #(VB a) := by
        rw [hU20_sz a, (hVBprops a).2.2]
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hε_small]) (Nat.cast_nonneg _)) hntB_ge
      have hsub_f : U20_last.filter (fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ / 2) * (ntB : ℝ) * p) ⊆
          U20_last.filter (fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ - 2 * ε) * #(VB a) * p) := by
        intro u hu; obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨hu1, ?_⟩; rw [(hVBprops a).2.2]
        have : d₀ / 2 ≤ d₀ - 2 * ε := by linarith only [hε_d, hd₀]
        have hmul : (d₀ / 2) * (ntB : ℝ) * p ≤ (d₀ - 2 * ε) * (ntB : ℝ) * p := by
          calc (d₀ / 2) * (ntB : ℝ) * p = (d₀ / 2) * ((ntB : ℝ) * p) := by ring
            _ ≤ (d₀ - 2 * ε) * ((ntB : ℝ) * p) := mul_le_mul_of_nonneg_right this (mul_nonneg (Nat.cast_nonneg _) hp.le)
            _ = (d₀ - 2 * ε) * (ntB : ℝ) * p := by ring
        linarith only [hu2, hmul]
      have hle : (#(U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ / 2) * (ntB : ℝ) * p) : ℝ) ≤
          (#(U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ - 2 * ε) * #(VB a) * p) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_f
      have hreg := reg_low_deg_card (Γ \ R) hp hε (hUregB _ _ hne').1 (hVBprops a).1 hVBsz (hUregB _ _ hne').2 (by rw [hU20_sz]; omega)
      rw [hUsz] at hreg
      have hreg' : (#(U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ - 2 * ε) * #(VB a) * p) : ℝ) ≤ ε * m₁ := by
        convert hreg using 2
        congr 1
        ext u
        simp only [Finset.mem_filter, U20_last]
        refine and_congr_right fun _ => ?_
        have hEq : @Finset.filter (Fin N) ((Γ \ R).Adj u) _ (VB a) =
            @Finset.filter (Fin N) ((Γ \ R).Adj u) (fun _ => Classical.propDecidable _) (VB a) := by
          ext v; simp only [Finset.mem_filter]
        rw [hEq]
      exact le_trans hle hreg'
    have hsR : ∑ a : Fin 20, (#(U20_last.filter fun u => ((VR a).filter (R.Adj u)).card < (d₀ / 2) * (ntR : ℝ) * p) : ℝ) ≤ 20 * (ε * m₁) := by
      calc _ ≤ ∑ _a : Fin 20, (ε * m₁) := Finset.sum_le_sum fun a _ => hlowR a
        _ = 20 * (ε * m₁) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsB : ∑ a : Fin 20, (#(U20_last.filter fun u => ((VB a).filter ((Γ \ R).Adj u)).card < (d₀ / 2) * (ntB : ℝ) * p) : ℝ) ≤ 20 * (ε * m₁) := by
      calc _ ≤ ∑ _a : Fin 20, (ε * m₁) := Finset.sum_le_sum fun a _ => hlowB a
        _ = 20 * (ε * m₁) := by simp [Finset.sum_const, nsmul_eq_mul]
    have h40ε : 40 * (ε * m₁) ≤ (1 / 10 : ℝ) * m₁ := by
      have : 40 * ε ≤ 1 / 10 := by linarith
      calc 40 * (ε * m₁) = (40 * ε) * m₁ := by ring
        _ ≤ (1 / 10 : ℝ) * m₁ := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    linarith
  have hV₂₁_sz : αr * (N : ℝ) ≤ #V₂₁ := by
    have hsdiff : #(U20_last \ V₂₁) + #V₂₁ = #U20_last := Finset.card_sdiff_add_card_eq_card hV₂₁_sub
    have hsdiff_r : (#(U20_last \ V₂₁) : ℝ) + (#V₂₁ : ℝ) = (m₁ : ℝ) := by
      rw [hUsz] at hsdiff; exact_mod_cast hsdiff
    linarith
  have hV₂₁_disj : ∀ a : Fin 20, Disjoint (U20 a) V₂₁ := fun a =>
    Disjoint.mono_right hV₂₁_sub (hUdisj _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
  -- Embed Hb into V₂₁ inside Γ, then apply H1 Ramsey
  have hΓ_triv : (1 - 3 * d₀) * eCount Γ V₂₁ V₂₁ ≤ eCount Γ V₂₁ V₂₁ := by
    have hnn := eCount_nonneg Γ V₂₁ V₂₁
    have : 1 - 3 * d₀ ≤ 1 := by linarith
    calc (1 - 3 * d₀) * eCount Γ V₂₁ V₂₁ ≤ 1 * eCount Γ V₂₁ V₂₁ := mul_le_mul_of_nonneg_right this hnn
      _ = eCount Γ V₂₁ V₂₁ := one_mul _
  obtain ⟨φ, hφ_le, hφ_W, _⟩ := hEmb V₂₁ hV₂₁_sz Γ le_rfl hΓ_triv
  set W_φ := Finset.univ.filter (φ · ∈ V₂₁)
  rcases hHb_ram W_φ hφ_W (Hb ⊓ R.comap φ) inf_le_left with hWinR | hWinB
  · -- Red wins
    have hP1 : ∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * (N : ℝ) →
        T.IsTree → T.maxDegree ≤ 400 * ℓ →
        ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁,
          ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → R.Adj (ψ x).1 (ψ y).1 := by
      intro m T hm1 hm_le hT hTdeg
      obtain ⟨ψ₀, hψ₀⟩ := hWinR m T hm1 (le_trans hm_le hc_cH) hT hTdeg
      refine ⟨⟨fun x => ⟨φ (ψ₀ x).1, (Finset.mem_filter.mp (ψ₀ x).2).2⟩, ?_⟩, ?_⟩
      · intro x y hxy
        exact ψ₀.injective (Subtype.ext (φ.injective (congrArg Subtype.val hxy)))
      · intro x y hxy; exact (hψ₀ x y hxy).2
    have hV_no_Bad : ∀ a b c, b ≠ c → Disjoint (VR a) (BadR b c) := fun a b c hne =>
      Disjoint.mono_right (fun x hx => Finset.mem_biUnion.mpr ⟨(b, c),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by rw [if_pos hne]; exact hx⟩) (hVRprops a).2.1
    have h21_no_Bad : ∀ b c, b ≠ c → Disjoint V₂₁ (BadR b c) := fun b c hne =>
      Finset.disjoint_left.mpr fun u hu huB => (Finset.mem_filter.mp hu).2.1
        (Finset.mem_biUnion.mpr ⟨(b, c), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by rw [if_pos hne]; exact huB⟩)
    exact assemble_host_output hR (Or.inl le_rfl) hp hd₀ hε₃
      hαr hc hc_c₀ hc_αr hc_dα hK₀ hm₁_ge hntR_ge hntR_le hK_pad hcN_le hNp2 hNp
      hup (hCyc R hR) U20 VR BadR V₂₁ hU20_disj hU20_sz (fun a => (hVRprops a).1)
      (fun a => (hVRprops a).2.2) hV₂₁_disj hV₂₁_sz hBadR_prop hV_no_Bad h21_no_Bad hVRdeg
      (fun u hu a => (Finset.mem_filter.mp hu).2.2.2.1 a) hP1
  · -- Blue wins
    have hP1 : ∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * (N : ℝ) →
        T.IsTree → T.maxDegree ≤ 400 * ℓ →
        ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁,
          ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → (Γ \ R).Adj (ψ x).1 (ψ y).1 := by
      intro m T hm1 hm_le hT hTdeg
      obtain ⟨ψ₀, hψ₀⟩ := hWinB m T hm1 (le_trans hm_le hc_cH) hT hTdeg
      refine ⟨⟨fun x => ⟨φ (ψ₀ x).1, (Finset.mem_filter.mp (ψ₀ x).2).2⟩, ?_⟩, ?_⟩
      · intro x y hxy
        exact ψ₀.injective (Subtype.ext (φ.injective (congrArg Subtype.val hxy)))
      · intro x y hxy
        have hdiff := hψ₀ x y hxy
        rw [SimpleGraph.sdiff_adj] at hdiff ⊢
        exact ⟨hφ_le hdiff.1, fun hRadj => hdiff.2 ⟨hdiff.1, hRadj⟩⟩
    have hV_no_Bad : ∀ a b c, b ≠ c → Disjoint (VB a) (BadB b c) := fun a b c hne =>
      Disjoint.mono_right (fun x hx => Finset.mem_biUnion.mpr ⟨(b, c),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by rw [if_pos hne]; exact hx⟩) (hVBprops a).2.1
    have h21_no_Bad : ∀ b c, b ≠ c → Disjoint V₂₁ (BadB b c) := fun b c hne =>
      Finset.disjoint_left.mpr fun u hu huB => (Finset.mem_filter.mp hu).2.2.1
        (Finset.mem_biUnion.mpr ⟨(b, c), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by rw [if_pos hne]; exact huB⟩)
    exact assemble_host_output hR (Or.inr le_rfl) hp hd₀ hε₃
      hαr hc hc_c₀ hc_αr hc_dα hK₀ hm₁_ge hntB_ge hntB_le hK_pad hcN_le hNp2 hNp
      hup (hCyc (Γ \ R) hB_le_Γ) U20 VB BadB V₂₁ hU20_disj hU20_sz (fun a => (hVBprops a).1)
      (fun a => (hVBprops a).2.2) hV₂₁_disj hV₂₁_sz hBadB_prop hV_no_Bad h21_no_Bad hVBdeg
      (fun u hu a => by convert (Finset.mem_filter.mp hu).2.2.2.2 a) hP1

end Assembly

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2.H2 := by
  classical
  intro hH1 hH2 δ hδ0 hδ1 ℓ hℓ hδℓ
  -- Step 1: Call H1 (400 * ℓ)
  obtain ⟨d₀, c_H, Δ, N_H, hd₀, hd₀_le, hc_H, hΔ, hH1_graph⟩ := hH1 (400 * ℓ) (by omega)
  -- Step 2: Call outer H2 with δ, ℓ, d₀
  obtain ⟨ε₂, ⟨hε₂0, hε₂1⟩, ε₃, ⟨hε₃0, hε₃1⟩, hH2_inner⟩ :=
    hH2 δ ⟨hδ0, hδ1⟩ ℓ hℓ hδℓ d₀ ⟨hd₀, hd₀_le⟩
  -- Step 3: Stage-1 (and ONLY!) Regularity + 3-color Ramsey constants
  set s₀ := Nat.ceil (10 / d₀) + 2
  have hs₀_ge : 10 / d₀ + 2 ≤ (s₀ : ℝ) := by
    have : 10 / d₀ ≤ (Nat.ceil (10 / d₀) : ℝ) := Nat.le_ceil _
    dsimp only [s₀]; push_cast; linarith
  set s := 20 + s₀
  obtain ⟨R₁, η₁, hR₁, hη₁, hRam⟩ := ramsey3_almost_complete s
  set ε := min (min ε₂ (d₀ / 1000)) (min (1 / 40000 : ℝ) (η₁ / 2))
  have hε0 : 0 < ε := by
    dsimp only [ε]; positivity
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_d : ε ≤ d₀ / 1000 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_small : ε ≤ 1 / 40000 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_η : ε ≤ η₁ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε4 : ε ≤ 1 / 4 := by linarith
  obtain ⟨T_max, S_min, β_reg, hT_ge, hS_ge1, hβ0, _hβ1, hReg⟩ :=
    sparse_regularity_2color ε 2 R₁ hε0 hε4 (by norm_num : (1 : ℝ) ≤ 2) hR₁
  set αr : ℝ := 1 / (4 * (T_max : ℝ))
  have hT_pos : (0 : ℝ) < (T_max : ℝ) := by
    have : 1 ≤ T_max := le_trans hR₁ hT_ge
    exact_mod_cast this
  have hαr0 : 0 < αr := by dsimp only [αr]; positivity
  have hαr1 : αr ≤ 1 := by
    dsimp only [αr]
    have hT1 : (1 : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast (le_trans hR₁ hT_ge)
    rw [div_le_one (by positivity)]; linarith
  -- Step 4: Call inner H2 with αr and Δ
  obtain ⟨Kb, hKb, K₀, hK₀, c₀, ⟨hc₀0, hc₀1⟩, N₀_H2, hH2_graph⟩ :=
    hH2_inner αr ⟨hαr0, hαr1⟩ Δ hΔ
  set c : ℝ := min (c_H / (2 * (Kb : ℝ))) (min c₀ (d₀ * αr / 100))
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hc_cH_ratio : c ≤ c_H / (2 * (Kb : ℝ)) := min_le_left _ _
  have hc_c₀ : c ≤ c₀ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_dα : c ≤ d₀ * αr / 100 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hc_αr : c ≤ αr / 4 := by
    have : d₀ * αr / 100 ≤ αr / 4 := by nlinarith
    linarith
  have hc_le1 : c ≤ 1 := by linarith
  -- Step 5: Compute large enough threshold N₀_final
  obtain ⟨M₁, hM₁⟩ := exists_nat_le_rpow (8 * (R₁ : ℝ) * K₀ / β_reg) (1 / 2 + 2 * δ) (by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_nat_le_rpow ((4 * K₀ + 1) / c) (1 / 2 + 2 * δ) (by positivity)
  obtain ⟨M₃, hM₃⟩ := exists_nat_le_rpow (192 * K₀ / (d₀ * αr)) (4 * δ) (by positivity)
  obtain ⟨M₄, hM₄⟩ := exists_nat_le_rpow (80 / (d₀ * αr)) (1 / 2 + 2 * δ) (by positivity)
  set N_big := max (max (max N₀_H2 (Kb * (N_H + 2))) (max (R₁ * (S_min + 10)) (Nat.ceil (100000 / (2 * αr)) + 1)))
    (max (max M₁ M₂) (max M₃ (max M₄ 1)))
  refine ⟨c, N_big, hc0, fun N hN => ?_⟩
  have hN_H2 : N₀_H2 ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN_Kb : Kb * (N_H + 2) ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN_R1 : R₁ * (S_min + 10) ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN_m1 : Nat.ceil (100000 / (2 * αr)) + 1 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN_M1 : M₁ ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN_M2 : M₂ ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN_M3 : M₃ ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hN_M4 : M₄ ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_trans (le_max_right _ _) hN)
  have hN_ge1 : 1 ≤ N := by
    have : 1 ≤ R₁ * (S_min + 10) := by nlinarith
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Build Hb on Fin (N / Kb)
  have hN_div_Kb : N_H ≤ N / Kb := by
    have : Kb * N_H ≤ N := le_trans (Nat.mul_le_mul_left Kb (by omega : N_H ≤ N_H + 2)) hN_Kb
    exact (Nat.le_div_iff_mul_le (by omega : 0 < Kb)).mpr (by rw [mul_comm]; exact this)
  obtain ⟨Hb, hHb_deg, hHb_edges, hHb_prop⟩ := hH1_graph (N / Kb) hN_div_Kb
  -- Get Γ and p from H2
  obtain ⟨Γ, p, hp_lo, hp_hi, hΓ_edges, hup_raw, hlow_raw, hEmb_raw, hF_all⟩ :=
    hH2_graph N hN_H2 Hb hHb_deg hHb_edges
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  -- Establish key asymptotic bounds for N ≥ N_big
  have hN_div_Kb_ge : (N : ℝ) / (2 * (Kb : ℝ)) ≤ ((N / Kb : ℕ) : ℝ) := by
    have hKb_pos : (0 : ℝ) < (Kb : ℝ) := by exact_mod_cast (by omega : 0 < Kb)
    have h2Kb_le : 2 * Kb ≤ N := by
      have h1 : Kb * 2 ≤ Kb * (N_H + 2) := Nat.mul_le_mul_left Kb (by omega)
      omega
    have hmod : N = Kb * (N / Kb) + N % Kb := (Nat.div_add_mod N Kb).symm
    have hrem : N % Kb < Kb := Nat.mod_lt N (by omega)
    have hq1 : 1 ≤ N / Kb := (Nat.le_div_iff_mul_le (by omega : 0 < Kb)).mpr (by omega)
    have hKb_le_mul : Kb ≤ Kb * (N / Kb) := Nat.le_mul_of_pos_right Kb hq1
    have h1 : N ≤ 2 * Kb * (N / Kb) := by
      have : 2 * Kb * (N / Kb) = Kb * (N / Kb) + Kb * (N / Kb) := by ring
      omega
    have h1r : (N : ℝ) ≤ 2 * (Kb : ℝ) * ((N / Kb : ℕ) : ℝ) := by exact_mod_cast h1
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h1r])
  have hc_cH : c * (N : ℝ) ≤ c_H * ((N / Kb : ℕ) : ℝ) := by
    have hKb_pos : (0 : ℝ) < (Kb : ℝ) := by exact_mod_cast (by omega : 0 < Kb)
    calc c * (N : ℝ) ≤ (c_H / (2 * (Kb : ℝ))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hc_cH_ratio hN_pos.le
      _ = c_H * ((N : ℝ) / (2 * (Kb : ℝ))) := by ring
      _ ≤ c_H * ((N / Kb : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hN_div_Kb_ge hc_H.le
  have h10R1_le : 10 * R₁ ≤ N := by
    have h1 : R₁ * 10 ≤ R₁ * (S_min + 10) := Nat.mul_le_mul_left R₁ (by omega)
    omega
  have hSmin_le : S_min ≤ N / R₁ := by
    have : R₁ * S_min ≤ N := le_trans (Nat.mul_le_mul_left R₁ (by omega : S_min ≤ S_min + 10)) hN_R1
    exact (Nat.le_div_iff_mul_le (by omega : 0 < R₁)).mpr (by rw [mul_comm]; exact this)
  have hs_init_pos : 0 < N / R₁ := lt_of_lt_of_le (by omega) hSmin_le
  have hN_div_R1_ge : (9 / 10 : ℝ) * ((N : ℝ) / (R₁ : ℝ)) ≤ ((N / R₁ : ℕ) : ℝ) := by
    have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast (by omega : 0 < R₁)
    have hmod : N = R₁ * (N / R₁) + N % R₁ := (Nat.div_add_mod N R₁).symm
    have hrem : N % R₁ < R₁ := Nat.mod_lt N (by omega)
    have hq10 : 10 ≤ N / R₁ := (Nat.le_div_iff_mul_le (by omega : 0 < R₁)).mpr (by omega)
    have h9R : 9 * R₁ ≤ R₁ * (N / R₁) := by
      have := Nat.mul_le_mul_left R₁ (by omega : 9 ≤ N / R₁)
      linarith only [this]
    have h10R : 10 * R₁ * (N / R₁) = 10 * (R₁ * (N / R₁)) := by ring
    have h1 : 9 * N ≤ 10 * R₁ * (N / R₁) := by omega
    have h1r : 9 * (N : ℝ) ≤ 10 * (R₁ : ℝ) * ((N / R₁ : ℕ) : ℝ) := by exact_mod_cast h1
    rw [show (9 / 10 : ℝ) * ((N : ℝ) / (R₁ : ℝ)) = (9 * (N : ℝ)) / (10 * (R₁ : ℝ)) by ring]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hN_rpow_inv : (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) = 1 := by
    rw [← Real.rpow_add hN_pos]
    have : -(1 / 2 : ℝ) + 2 * δ + ((1 / 2 : ℝ) - 2 * δ) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hp_inv_le : 1 / p ≤ 4 * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by
    rw [div_le_iff₀ hp_pos]
    calc (1 : ℝ) = ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4) * (4 * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ)) := by
          have : ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4) * (4 * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ)) =
              (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by ring
          rw [this, hN_rpow_inv]
      _ ≤ p * (4 * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ)) :=
          mul_le_mul_of_nonneg_right hp_lo (by positivity)
      _ = 4 * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) * p := by ring
  have hK_over_p_le : K₀ / p ≤ 4 * K₀ * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by
    calc K₀ / p = K₀ * (1 / p) := by ring
      _ ≤ K₀ * (4 * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ)) := mul_le_mul_of_nonneg_left hp_inv_le hK₀.le
      _ = 4 * K₀ * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by ring
  have hN_rpow_split : (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) * (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    have : ((1 / 2 : ℝ) - 2 * δ) + ((1 / 2 : ℝ) + 2 * δ) = 1 := by ring
    rw [this, Real.rpow_one]
  have hK_beta : K₀ / p ≤ β_reg * ((N / R₁ : ℕ) : ℝ) := by
    have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast (by omega : 0 < R₁)
    have h1 := hM₁ N hN_M1
    have h2 : 8 * (R₁ : ℝ) * K₀ ≤ β_reg * (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) := by
      have := (div_le_iff₀ hβ0).mp h1
      linarith
    have h3 : 4 * K₀ * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) ≤ β_reg * ((N : ℝ) / (2 * (R₁ : ℝ))) := by
      rw [show β_reg * ((N : ℝ) / (2 * (R₁ : ℝ))) = (β_reg * (N : ℝ)) / (2 * (R₁ : ℝ)) by ring]
      rw [le_div_iff₀ (by positivity)]
      calc 4 * K₀ * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) * (2 * (R₁ : ℝ))
          = (8 * (R₁ : ℝ) * K₀) * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by ring
        _ ≤ (β_reg * (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = β_reg * ((N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) * (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)) := by ring
        _ = β_reg * (N : ℝ) := by rw [hN_rpow_split]
    have h4 : (N : ℝ) / (2 * (R₁ : ℝ)) ≤ ((N / R₁ : ℕ) : ℝ) := by
      have : (N : ℝ) / (2 * (R₁ : ℝ)) ≤ (9 / 10 : ℝ) * ((N : ℝ) / (R₁ : ℝ)) := by
        rw [show (N : ℝ) / (2 * (R₁ : ℝ)) = (1 / 2 : ℝ) * ((N : ℝ) / (R₁ : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hN_pos.le hR1_pos.le)
      exact le_trans this hN_div_R1_ge
    exact le_trans hK_over_p_le (le_trans h3 (mul_le_mul_of_nonneg_left h4 hβ0.le))
  have hK_pad : K₀ / p + 1 ≤ c * (N : ℝ) := by
    have h1 := hM₂ N hN_M2
    have h2 : 4 * K₀ + 1 ≤ c * (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) := by
      have := (div_le_iff₀ hc0).mp h1
      linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) :=
      Real.one_le_rpow hN1 (by linarith)
    calc K₀ / p + 1 ≤ 4 * K₀ * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) + 1 * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by linarith
      _ = (4 * K₀ + 1) * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) := by ring
      _ ≤ (c * (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)) * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = c * ((N : ℝ) ^ ((1 / 2 : ℝ) - 2 * δ) * (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ)) := by ring
      _ = c * (N : ℝ) := by rw [hN_rpow_split]
  have hNp2 : 12 * K₀ / (d₀ * αr) ≤ (N : ℝ) * p ^ 2 := by
    have h1 := hM₃ N hN_M3
    have hpow : (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4) ^ 2 = (N : ℝ) ^ (4 * δ) / 16 := by
      have hsq : ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ)) ^ 2 = (N : ℝ) ^ (-(1 : ℝ) + 4 * δ) := by
        rw [sq, ← Real.rpow_add hN_pos]; congr 1; ring
      have hmul : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * δ) = (N : ℝ) ^ (4 * δ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * δ)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * δ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + 4 * δ)) := (Real.rpow_add hN_pos _ _).symm
          _ = (N : ℝ) ^ (4 * δ) := by congr 1; ring
      calc (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4) ^ 2
          = ((N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ)) ^ 2) / 16 := by ring
        _ = ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * δ)) / 16 := by rw [hsq]
        _ = (N : ℝ) ^ (4 * δ) / 16 := by rw [hmul]
    have hsq_le : ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4) ^ 2 ≤ p ^ 2 :=
      pow_le_pow_left₀ (by positivity) hp_lo 2
    have h2 : (N : ℝ) ^ (4 * δ) / 16 ≤ (N : ℝ) * p ^ 2 := by
      rw [← hpow]; exact mul_le_mul_of_nonneg_left hsq_le hN_pos.le
    have h3 : 12 * K₀ / (d₀ * αr) = (192 * K₀ / (d₀ * αr)) / 16 := by ring
    linarith
  have hNp : 20 ≤ d₀ * αr * (N : ℝ) * p := by
    have h1 := hM₄ N hN_M4
    have h2 : 80 ≤ d₀ * αr * (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) := by
      have := (div_le_iff₀ (mul_pos hd₀ hαr0)).mp h1
      linarith
    have hmul : (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4) = (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) / 4 := by
      have h3 : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) = (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + (-(1 / 2 : ℝ) + 2 * δ)) := (Real.rpow_add hN_pos _ _).symm
          _ = (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) := by congr 1; ring
      calc (N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4)
          = ((N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ)) / 4 := by ring
        _ = (N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) / 4 := by rw [h3]
    have h3 : d₀ * αr * ((N : ℝ) ^ ((1 / 2 : ℝ) + 2 * δ) / 4) ≤ d₀ * αr * (N : ℝ) * p := by
      rw [← hmul]
      calc d₀ * αr * ((N : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4))
          = (d₀ * αr * (N : ℝ)) * ((N : ℝ) ^ (-(1 / 2 : ℝ) + 2 * δ) / 4) := by ring
        _ ≤ (d₀ * αr * (N : ℝ)) * p := mul_le_mul_of_nonneg_left hp_lo (by positivity)
        _ = d₀ * αr * (N : ℝ) * p := by ring
    linarith
  have hcN_le : c * (N : ℝ) ≤ (N : ℝ) := by
    calc c * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hc_le1 hN_pos.le
      _ = (N : ℝ) := one_mul _
  -- Wrap H2's hypotheses cleanly using eCount / sDens / isSparseReg
  have hup : ∀ U W : Finset (Fin N), K₀ / p ≤ #U → K₀ / p ≤ #W → sDens Γ p U W ≤ 3 / 2 := hup_raw
  have hlow : ∀ U W : Finset (Fin N), Disjoint U W → αr * (N : ℝ) ≤ #U → αr * (N : ℝ) ≤ #W → 3 / 4 ≤ sDens Γ p U W := hlow_raw
  have hEmb : ∀ W : Finset (Fin N), αr * (N : ℝ) ≤ #W → ∀ F ≤ Γ, (1 - 3 * d₀) * eCount Γ W W ≤ eCount F W W →
      ∃ φ : Fin (N / Kb) ↪ Fin N, Hb ≤ Γ.comap φ ∧
        (99 / 100 : ℝ) * ((N / Kb : ℕ) : ℝ) ≤ #(Finset.univ.filter (φ · ∈ W)) ∧
        (1 - 4 * d₀) * eCount Hb Finset.univ Finset.univ ≤ eCount (Hb ⊓ F.comap φ) Finset.univ Finset.univ := hEmb_raw
  have hGKRS : ∀ F ≤ Γ, ∀ A B : Finset (Fin N), Disjoint A B → αr * (N : ℝ) ≤ #A → αr * (N : ℝ) ≤ #B →
      d₀ / 4 ≤ sDens F p A B → isSparseReg F p ε₂ A B →
      ∃ Bad : Finset (Fin N), (#Bad : ℝ) ≤ d₀ * αr * (N : ℝ) / 100000 ∧
        ∀ x ∉ Bad ∪ A ∪ B, ∀ y ∉ Bad ∪ A ∪ B,
        ∀ S₁ ⊆ A.filter (F.Adj x), ∀ S₂ ⊆ B.filter (F.Adj y),
          ε₃ * #A * p ≤ #S₁ → ε₃ * #B * p ≤ #S₂ → d₀ / 16 ≤ sDens F p S₁ S₂ :=
    fun F hF => (hF_all F hF).1
  have hCyc : ∀ F ≤ Γ, ∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c₀ * (N : ℝ) →
      ∀ (u : Fin L → Fin N) (S : Fin L → Finset (Fin N)),
        (∀ x, #(Finset.univ.filter (u · = x)) ≤ 3) →
        (∀ r, Disjoint (S r) (S (r + 1)) ∧ (∀ v ∈ S r, F.Adj (u r) v) ∧
          d₀ * αr * (N : ℝ) * p / 100 ≤ #(S r)) →
        (∀ r, ∀ A ⊆ S r, ∀ B ⊆ S (r + 1),
          (100 * ε₃ / d₀) * #(S r) ≤ #A → (100 * ε₃ / d₀) * #(S (r + 1)) ≤ #B →
          d₀ / 16 ≤ sDens F p A B) →
        ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F.Adj (f r) (f (r + 1)) :=
    fun F hF => (hF_all F hF).2
  -- Return host graph Γ and handle arbitrary 2-coloring R ≤ Γ
  refine ⟨Γ, hΓ_edges, fun R hR => ?_⟩
  have hB_le_Γ : Γ \ R ≤ Γ := fun _ _ h => by rw [SimpleGraph.sdiff_adj] at h; exact h.1
  -- Build initial equal-sized partition P₀ of size R₁ with part size N / R₁
  obtain ⟨C_init, hC_sub, hC_disj, hC_card⟩ := chunk_finset (Finset.univ : Finset (Fin N)) (N / R₁) hs_init_pos
  have hR1_le_C : R₁ ≤ #C_init := by
    rw [hC_card, Finset.card_univ, Fintype.card_fin]
    exact (Nat.le_div_iff_mul_le hs_init_pos).mpr (Nat.mul_div_le N R₁)
  obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq hR1_le_C
  have hP₀_sz : ∀ B ∈ P₀, #B = N / R₁ := fun B hB => (hC_sub B (hP₀_sub hB)).2
  have hP₀_disj : (P₀ : Set (Finset (Fin N))).PairwiseDisjoint id :=
    hC_disj.subset (Finset.coe_subset.mpr hP₀_sub)
  have hup_reg : ∀ U W : Finset (Fin N),
      β_reg * ((N / R₁ : ℕ) : ℝ) ≤ #U → β_reg * ((N / R₁ : ℕ) : ℝ) ≤ #W →
      sDens R p U W ≤ 2 ∧ sDens (Γ \ R) p U W ≤ 2 := by
    intro U W hU hW
    have hΓ := hup U W (le_trans hK_beta hU) (le_trans hK_beta hW)
    have hden_nn : 0 ≤ (#U : ℝ) * (#W : ℝ) * p :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp_pos.le
    have hR_le : sDens R p U W ≤ sDens Γ p U W :=
      div_le_div_of_nonneg_right (eCount_le_of_le hR U W) hden_nn
    have hB_le : sDens (Γ \ R) p U W ≤ sDens Γ p U W :=
      div_le_div_of_nonneg_right (eCount_le_of_le hB_le_Γ U W) hden_nn
    exact ⟨le_trans hR_le (le_trans hΓ (by norm_num)), le_trans hB_le (le_trans hΓ (by norm_num))⟩
  -- Apply 2-color Sparse Regularity Lemma
  obtain ⟨r', m₁, sub', hr'1, hm₁_pos, hR1r_le, hcov, hsub', hPcard, hPdisj, hirr⟩ :=
    hReg R (Γ \ R) p hp_pos P₀ (N / R₁) hSmin_le hP₀_card hP₀_sz hP₀_disj hup_reg
  set P := P₀.biUnion sub'
  have hPsz : ∀ A ∈ P, #A = m₁ := by
    intro A hA
    obtain ⟨B, hB, hAB⟩ := Finset.mem_biUnion.mp hA
    exact ((hsub' B hB).2.1 A hAB).2
  have hm₁_ge : 2 * αr * (N : ℝ) ≤ m₁ := by
    have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast (by omega : 0 < R₁)
    have h1 : (19 / 20 : ℝ) * ((9 / 10 : ℝ) * ((N : ℝ) / (R₁ : ℝ))) ≤ (r' : ℝ) * (m₁ : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hN_div_R1_ge (by norm_num)) hcov
    have h2 : (1 / 2 : ℝ) * (N : ℝ) ≤ ((R₁ * r' : ℕ) : ℝ) * (m₁ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hR1_pos.le
      have hL : (R₁ : ℝ) * ((19 / 20 : ℝ) * ((9 / 10 : ℝ) * ((N : ℝ) / (R₁ : ℝ)))) = (171 / 200 : ℝ) * (N : ℝ) := by
        field_simp [hR1_pos.ne']; ring
      have hR : (R₁ : ℝ) * ((r' : ℝ) * (m₁ : ℝ)) = ((R₁ * r' : ℕ) : ℝ) * (m₁ : ℝ) := by push_cast; ring
      linarith
    have h3 : ((R₁ * r' : ℕ) : ℝ) * (m₁ : ℝ) ≤ (T_max : ℝ) * (m₁ : ℝ) := by
      have hle : ((R₁ * r' : ℕ) : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast hR1r_le
      exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
    have h4 : (N : ℝ) / (2 * (T_max : ℝ)) ≤ (m₁ : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h5 : 2 * αr * (N : ℝ) = (N : ℝ) / (2 * (T_max : ℝ)) := by dsimp only [αr]; ring
    linarith
  have hm₁_big : 100000 ≤ m₁ := by
    have h1 : 100000 / (2 * αr) ≤ (N : ℝ) := by
      have hc1 : 100000 / (2 * αr) ≤ (Nat.ceil (100000 / (2 * αr)) : ℝ) := Nat.le_ceil _
      have hc2 : (Nat.ceil (100000 / (2 * αr)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (100000 / (2 * αr)) ≤ N)
      exact le_trans hc1 hc2
    have h2 : (100000 : ℝ) ≤ 2 * αr * (N : ℝ) := (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (mul_comm _ _)
    have h3 : (100000 : ℝ) ≤ (m₁ : ℝ) := le_trans h2 hm₁_ge
    exact_mod_cast h3
  -- Apply 3-color Ramsey on almost-complete regular reduced graph
  set good : Finset (Fin N) → Finset (Fin N) → Prop :=
    fun A B => isSparseReg R p ε A B ∧ isSparseReg (Γ \ R) p ε A B
  have hgood_sym : ∀ A B, good A B → good B A := fun _ _ h => ⟨isSparseReg_comm h.1, isSparseReg_comm h.2⟩
  set col : Finset (Fin N) → Finset (Fin N) → Fin 3 := fun A B =>
    if sDens (Γ \ R) p A B < d₀ then 0 else if sDens R p A B < d₀ then 1 else 2
  have hcol_sym : ∀ A B, col A B = col B A := fun A B => by
    dsimp only [col]; rw [sDens_comm (Γ \ R) p A B, sDens_comm R p A B]
  have hP_ge_R1 : R₁ ≤ #P := by rw [hPcard]; exact Nat.le_mul_of_pos_right R₁ hr'1
  have hbad_le : (#((P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧ ¬ good e.1 e.2) : ℝ) ≤ η₁ * (#P : ℝ) ^ 2 := by
    have hε_le_η : ε ≤ η₁ := by linarith
    exact le_trans hirr (mul_le_mul_of_nonneg_right hε_le_η (sq_nonneg _))
  obtain ⟨c_ram, T, hTP, hTcard, hTprop⟩ := hRam P hP_ge_R1 good hgood_sym hbad_le col hcol_sym
  -- Enumerate T as U : Fin (20 + s₀) → Finset (Fin N)
  set eT : Fin (20 + s₀) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard] : Fintype.card T = 20 + s₀)).symm
  set U : Fin (20 + s₀) → Finset (Fin N) := fun i => (eT i).1
  have hU_mem : ∀ i, U i ∈ T := fun i => (eT i).2
  have hU_inj : Function.Injective U := fun i j h => eT.injective (Subtype.ext h)
  have hUdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := fun i j hne =>
    hPdisj (hTP (hU_mem i)) (hTP (hU_mem j)) (fun h => hne (hU_inj h))
  have hUsz : ∀ i, #(U i) = m₁ := fun i => hPsz (U i) (hTP (hU_mem i))
  have hUgood : ∀ i j, i ≠ j → good (U i) (U j) ∧ col (U i) (U j) = c_ram := fun i j hne =>
    hTprop (U i) (hU_mem i) (U j) (hU_mem j) (fun h => hne (hU_inj h))
  -- Dispatch on c_ram ∈ {0, 1, 2}
  have hc_lt := c_ram.isLt
  rcases (by omega : c_ram.val = 0 ∨ c_ram.val = 1 ∨ c_ram.val = 2) with h0 | h1 | h2
  · -- Color 0: Red almost full (d_B < d₀)
    have hlight : ∀ i j, i ≠ j → sDens (Γ \ R) p (U i) (U j) < d₀ := by
      intro i j hne
      have hcol := (hUgood i j hne).2
      have hc0 : c_ram = 0 := Fin.ext h0
      rw [hc0] at hcol
      dsimp only [col] at hcol
      split_ifs at hcol with hlt1 hlt2
      · exact hlt1
      · exact absurd (congrArg Fin.val hcol) (by decide)
      · exact absurd (congrArg Fin.val hcol) (by decide)
    exact case_almost_mono hR (Or.inl le_rfl) (eCount_compl_add hR) hp_pos hd₀ hd₀_le hε0 hε_le2 hε_d hε_small
      hε₃0 hε₃1 hαr0 hc0 hc_c₀ hc_αr hc_dα hc_cH hK₀ hs₀_ge hm₁_ge hm₁_big hK_pad hcN_le hNp2 hNp
      hup hlow hEmb (hGKRS R hR) (hCyc R hR) (fun W hW => (hHb_prop W hW).2)
      U hUdisj hUsz (fun i j hne => (hUgood i j hne).1.1) hlight
  · -- Color 1: Blue almost full (d_R < d₀)
    have hlight : ∀ i j, i ≠ j → sDens R p (U i) (U j) < d₀ := by
      intro i j hne
      have hcol := (hUgood i j hne).2
      have hc1 : c_ram = 1 := Fin.ext h1
      rw [hc1] at hcol
      dsimp only [col] at hcol
      split_ifs at hcol with hlt1 hlt2
      · exact absurd (congrArg Fin.val hcol) (by decide)
      · exact hlt2
      · exact absurd (congrArg Fin.val hcol) (by decide)
    have hadd_rev : ∀ A B, eCount (Γ \ R) A B + eCount R A B = eCount Γ A B :=
      fun A B => by rw [add_comm]; exact eCount_compl_add hR A B
    exact case_almost_mono hR (Or.inr le_rfl) hadd_rev hp_pos hd₀ hd₀_le hε0 hε_le2 hε_d hε_small
      hε₃0 hε₃1 hαr0 hc0 hc_c₀ hc_αr hc_dα hc_cH hK₀ hs₀_ge hm₁_ge hm₁_big hK_pad hcN_le hNp2 hNp
      hup hlow hEmb (hGKRS (Γ \ R) hB_le_Γ) (hCyc (Γ \ R) hB_le_Γ) (fun W hW => (hHb_prop W hW).2)
      U hUdisj hUsz (fun i j hne => (hUgood i j hne).1.2) hlight
  · -- Color 2: Mixed (both d_R ≥ d₀ and d_B ≥ d₀)
    set U21 : Fin 21 → Finset (Fin N) := fun i => U ⟨i.1, by omega⟩
    have hU21_disj : ∀ i j : Fin 21, i ≠ j → Disjoint (U21 i) (U21 j) := fun i j hne =>
      hUdisj _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    have hU21_sz : ∀ i : Fin 21, #(U21 i) = m₁ := fun i => hUsz _
    have hU21_dense : ∀ i j : Fin 21, i ≠ j → d₀ ≤ sDens R p (U21 i) (U21 j) ∧ d₀ ≤ sDens (Γ \ R) p (U21 i) (U21 j) := by
      intro i j hne
      have hne' : (⟨i.1, by omega⟩ : Fin (20 + s₀)) ≠ ⟨j.1, by omega⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      have hcol := (hUgood _ _ hne').2
      have hc2 : c_ram = 2 := Fin.ext h2
      rw [hc2] at hcol
      dsimp only [col] at hcol
      split_ifs at hcol with hlt1 hlt2
      · exact absurd (congrArg Fin.val hcol) (by decide)
      · exact absurd (congrArg Fin.val hcol) (by decide)
      · push Not at hlt1 hlt2; exact ⟨hlt2, hlt1⟩
    exact case_mixed hR hp_pos hd₀ hd₀_le hε0 hε_le2 hε_d hε_small
      hε₃0 hε₃1 hαr0 hc0 hc_c₀ hc_αr hc_dα hc_cH hK₀ hm₁_ge hm₁_big hK_pad hcN_le hNp2 hNp
      hup hEmb hGKRS hCyc (fun W hW => (hHb_prop W hW).1) U21 hU21_disj hU21_sz
      (fun i j hne => ⟨(hUgood _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))).1.1, (hU21_dense i j hne).1⟩)
      (fun i j hne => ⟨(hUgood _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))).1.2, (hU21_dense i j hne).2⟩)

end OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R1
