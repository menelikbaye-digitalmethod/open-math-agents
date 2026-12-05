import OMAStatements.S_arxiv_2601_03437
import Mathlib

open OMA.S_arxiv_2601_03437

theorem OMA.actLetter_fst {n : ℕ} (k : ℕ) (l : ℕ × ℕ) (σ : Equiv.Perm (Fin n)) (e : Fin n → ℕ) :
    (actLetter k l (σ, e)).map Prod.fst = (actLetter k l (σ, 0)).map Prod.fst := by
  simp only [actLetter]
  split_ifs <;> rfl

theorem OMA.zero_act (k : ℕ) (hk1 : 0 < k) (hk2 : k < 3) (s : State 3) :
    act k (some [(2,1),(1,0)]) s = none := by
  obtain ⟨σ, e⟩ := s
  have key : ∀ τ : Equiv.Perm (Fin 3), ((actLetter k (1,0) (τ, (0 : Fin 3 → ℕ))).map Prod.fst).bind
      (fun ρ => (actLetter k (2,1) (ρ, (0 : Fin 3 → ℕ))).map Prod.fst) = none := by
    interval_cases k <;> decide
  simp only [act, List.foldr, Option.bind_some]
  rcases h1 : actLetter k (1,0) (σ, e) with _ | ⟨ρ, e1⟩
  · rfl
  · have hfst := OMA.actLetter_fst k (1,0) σ e
    rw [h1] at hfst
    have k2 := key σ
    rw [← hfst] at k2
    simp only [Option.map_some, Option.bind_some] at k2
    have hfst2 := OMA.actLetter_fst k (2,1) ρ e1
    rw [k2] at hfst2
    simp only [Option.bind_some]
    exact Option.map_eq_none_iff.mp hfst2

theorem OMA.inContext_inContext (b a b' a' : Word) (o : Operator) :
    inContext b a (inContext b' a' o) = inContext (b ++ b') (a' ++ a) o := by
  cases o <;> simp [inContext, List.append_assoc]

theorem OMA.transform_length (m shift : ℕ) (h v : Bool) (embed : ℕ → ℕ) (w : Word) :
    (transform m shift h v embed w).length = w.length := by
  cases v <;> simp [transform]

theorem OMA.no_len3 (w b a : Word) (hw : 3 ≤ w.length) :
    ¬ (inContext b a (some w) = some [(2,1),(1,0)]) := by
  intro h
  simp only [inContext, Option.map_some, Option.some.injEq] at h
  have := congrArg List.length h
  simp at this
  omega

theorem OMA.no_embed4 (m : ℕ) (hm : 4 ≤ m) (embed : ℕ → ℕ) (hmono : StrictMonoOn embed (Set.Iio m))
    (hlt : ∀ i < m, embed i < 3) : False := by
  have h01 : embed 0 < embed 1 :=
    hmono (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (by norm_num)
  have h12 : embed 1 < embed 2 :=
    hmono (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (by norm_num)
  have h23 : embed 2 < embed 3 :=
    hmono (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (by norm_num)
  have h3 := hlt 3 (by omega)
  omega

theorem OMA.gen_inv {u v : Operator} (h : Generated 3 u v) :
    ∀ b a : Word, (inContext b a u = some [(2,1),(1,0)] ↔ inContext b a v = some [(2,1),(1,0)]) := by
  induction h with
  | refl w => intro b a; exact Iff.rfl
  | symm h ih => intro b a; exact (ih b a).symm
  | trans h1 h2 ih1 ih2 => intro b a; exact (ih1 b a).trans (ih2 b a)
  | context before after hb ha h ih =>
      intro b a
      rw [OMA.inContext_inContext, OMA.inContext_inContext]
      exact ih _ _
  | relation h shift horizontal vertical embed hmono hlt =>
      intro b a
      have hnone : ¬ (inContext b a (none : Operator) = some [(2,1),(1,0)]) := by
        simp [inContext]
      cases h with
      | longZero d => exact (OMA.no_embed4 (d + 4) (by omega) embed hmono hlt).elim
      | longNonzero d => exact (OMA.no_embed4 (d + 4) (by omega) embed hmono hlt).elim
      | short hmem =>
          simp only [shortRelations, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact (OMA.no_embed4 4 le_rfl embed hmono hlt).elim
          · exact (OMA.no_embed4 4 le_rfl embed hmono hlt).elim
          · exact (OMA.no_embed4 4 le_rfl embed hmono hlt).elim
          · constructor
            · intro hc
              exact (OMA.no_len3 _ b a (by rw [OMA.transform_length]; simp) hc).elim
            · intro hc
              simp only [Option.map_some] at hc
              exact (OMA.no_len3 _ b a (by rw [OMA.transform_length]; simp) hc).elim
          · exact (OMA.no_embed4 4 le_rfl embed hmono hlt).elim
          · constructor
            · intro hc
              exfalso
              simp only [inContext, Option.map_some, Option.some.injEq] at hc
              have hl := congrArg List.length hc
              simp only [List.length_append, OMA.transform_length, List.length_cons,
                List.length_nil] at hl
              have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
              have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hb0
              subst ha0
              simp only [List.nil_append, List.append_nil] at hc
              unfold transform at hc
              cases horizontal <;> cases vertical <;> simp at hc <;> omega
            · intro hc; exact absurd hc hnone
          · constructor
            · intro hc
              exfalso
              simp only [inContext, Option.map_some, Option.some.injEq] at hc
              have hl := congrArg List.length hc
              simp only [List.length_append, OMA.transform_length, List.length_cons,
                List.length_nil] at hl
              have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
              have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hb0
              subst ha0
              simp only [List.nil_append, List.append_nil] at hc
              unfold transform at hc
              cases horizontal <;> cases vertical <;> simp at hc <;> omega
            · intro hc; exact absurd hc hnone
          · constructor
            · intro hc
              exact (OMA.no_len3 _ b a (by rw [OMA.transform_length]; simp) hc).elim
            · intro hc; exact absurd hc hnone
          · exact (OMA.no_embed4 4 le_rfl embed hmono hlt).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_03437.main) := by
  intro hmain
  have hv : Operator.Valid 3 (some [(2,1),(1,0)]) := by
    simp [Operator.Valid, Word.Valid]
  have hn : Operator.Valid 3 (none : Operator) := trivial
  have heq : Equivalent 3 (some [(2,1),(1,0)]) none := by
    intro k hk1 hk2 s
    rw [OMA.zero_act k hk1 hk2 s]
    rfl
  have hg := (hmain 3 (by norm_num) _ _ hv hn).mp heq
  have h2 := (OMA.gen_inv hg [] []).mp (by simp [inContext])
  simp [inContext] at h2
