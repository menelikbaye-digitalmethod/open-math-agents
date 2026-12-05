import OMAStatements.S_mo_513919
import Mathlib

open OMA.S_mo_513919

private def rename {n m : ℕ} (f : Fin n → Fin m) : Bounded n → Bounded m
  | .mem i j => .mem (f i) (f j)
  | .eq i j => .eq (f i) (f j)
  | .neg p => .neg (rename f p)
  | .conj p q => .conj (rename f p) (rename f q)
  | .disj p q => .disj (rename f p) (rename f q)
  | .all i p => .all (f i) (rename (Fin.cons 0 (Fin.succ ∘ f)) p)
  | .ex i p => .ex (f i) (rename (Fin.cons 0 (Fin.succ ∘ f)) p)

private theorem eval_rename {M : Type} (E : M → M → Prop) {n : ℕ} (p : Bounded n)
    {m : ℕ} (f : Fin n → Fin m) (v : Fin m → M) :
    (rename f p).eval E v ↔ p.eval E (v ∘ f) := by
  induction p generalizing m with
  | mem | eq => rfl
  | neg p ih => simp only [rename, Bounded.eval, ih]
  | conj p q ihp ihq | disj p q ihp ihq => simp only [rename, Bounded.eval, ihp, ihq]
  | all i p ih | ex i p ih =>
    have h (a : M) : Fin.cons a v ∘ Fin.cons 0 (Fin.succ ∘ f) = Fin.cons a (v ∘ f) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [Function.comp_def]
    simp only [rename, Bounded.eval, ih, h, Function.comp_apply]

private def impl {n : ℕ} (p q : Bounded n) : Bounded n := .disj (.neg p) q

private theorem eval_impl {M : Type} (E : M → M → Prop) {n : ℕ} (p q : Bounded n)
    (v : Fin n → M) : (impl p q).eval E v ↔ (p.eval E v → q.eval E v) := by
  classical
  simp only [impl, Bounded.eval]
  tauto

theorem OMA.solution : type_of% @OMA.S_mo_513919.main := by
  classical
  intro M E ext sep coll Adm yes no hy hn
  let lift := fun (p : Bounded 2) => rename (Fin.cons 1 (Fin.cons 0 Fin.elim0) : Fin 2 → Fin 4) p
  let cut : Bounded 2 := .ex 1 (rename Fin.castSucc yes)
  let graph : Bounded 3 := .conj
    (.all 1 (.mem 0 3))
    (.conj (.all 2 (impl (lift yes) (.mem 0 2)))
      (.all 1 (.neg (lift no))))
  refine ⟨cut, graph, ?_⟩
  intro X
  obtain ⟨C, hC⟩ := coll 0 (.disj yes no) Fin.elim0 X (by
    intro b hb
    by_cases h : Adm b
    · obtain ⟨w, hw⟩ := (hy b).mp h
      exact ⟨w, Or.inl hw⟩
    · obtain ⟨w, hw⟩ := (hn b).mp h
      exact ⟨w, Or.inr hw⟩)
  have hcut (b : M) : cut.eval E (Fin.cons b (Fin.cons C Fin.elim0)) ↔
      ∃ w, E w C ∧ yes.eval E (Fin.cons w (Fin.cons b Fin.elim0)) := by
    simp only [cut, Bounded.eval, Fin.cons_one, Fin.cons_zero, eval_rename]
    have h (w : M) : Fin.cons w (Fin.cons b (Fin.cons C Fin.elim0)) ∘
        (Fin.castSucc : Fin 2 → Fin 3) = Fin.cons w (Fin.cons b Fin.elim0) := by
      funext j
      fin_cases j <;> rfl
    simp only [h]
  have hc (b : M) (hb : E b X) : Adm b ↔ cut.eval E (Fin.cons b (Fin.cons C Fin.elim0)) := by
    rw [hcut]
    constructor
    · intro ha
      obtain ⟨w, hw, hp | hp⟩ := hC b hb
      · exact ⟨w, hw, hp⟩
      · exact False.elim ((hn b).mpr ⟨w, hp⟩ ha)
    · rintro ⟨w, _, hw⟩
      exact (hy b).mpr ⟨w, hw⟩
  obtain ⟨Y, hY⟩ := sep 1 cut (Fin.cons C Fin.elim0) X
  have hmem (b : M) : E b Y ↔ E b X ∧ Adm b := by
    rw [hY]
    exact and_congr_right (fun hb => (hc b hb).symm)
  refine ⟨C, Y, hc, hmem, ?_⟩
  have hg (w Z : M) : graph.eval E (Fin.cons w (Fin.cons Z (Fin.cons X Fin.elim0))) ↔
      (∀ b, E b Z → E b X) ∧
      (∀ b, E b X → yes.eval E (Fin.cons w (Fin.cons b Fin.elim0)) → E b Z) ∧
      (∀ b, E b Z → ¬ no.eval E (Fin.cons w (Fin.cons b Fin.elim0))) := by
    have hl (b : M) : Fin.cons b (Fin.cons w (Fin.cons Z (Fin.cons X Fin.elim0))) ∘
        (Fin.cons 1 (Fin.cons 0 Fin.elim0) : Fin 2 → Fin 4) = Fin.cons w (Fin.cons b Fin.elim0) := by
      funext j
      fin_cases j <;> rfl
    simp only [graph, Bounded.eval, eval_impl, lift, eval_rename, hl]
    rfl
  intro Z
  simp only [hg]
  constructor
  · rintro rfl w
    exact ⟨fun b hb => ((hmem b).mp hb).1,
      fun b hb hw => (hmem b).mpr ⟨hb, (hy b).mpr ⟨w, hw⟩⟩,
      fun b hb hw => (hn b).mpr ⟨w, hw⟩ ((hmem b).mp hb).2⟩
  · intro hz
    apply ext
    intro b
    rw [hmem]
    constructor
    · intro hb
      refine ⟨(hz X).1 b hb, ?_⟩
      by_contra ha
      obtain ⟨w, hw⟩ := (hn b).mp ha
      exact (hz w).2.2 b hb hw
    · rintro ⟨hb, ha⟩
      obtain ⟨w, hw⟩ := (hy b).mp ha
      exact (hz w).2.1 b hb hw
