import OMAReductions.R_Constant14_c14_lower_bound_improved_R2
import Mathlib.Tactic

/-!
Reduction R1 of Constant14.c14_lower_bound_improved.R2.H3:
Carries out complete depth-2 Tree Normal Form analysis for canonical pruned 6-state non-halting
pruned tables P:
1. Proves that all nine degenerate depth-1 and depth-2 blank-tape runners/oscillators — namely
   P 0 0 = (0, a₀, R), right runners P 1 0 = (1, b, R), left blank runner (0RB, 0LB), alternating
   right blank runner (0RB, 0RA), and exact period-2 oscillator (0RB, 0LA) — only ever query
   {(0, 0), (1, 0)} along the entire infinite run, forcing P q a = none everywhere else (H1).
2. Proves from canonical first-visit order at step 2 that P 1 0 = (q₂, b, d) satisfies q₂.val ≤ 2,
   and partitions the remaining 17 surviving depth-2 TNF configurations into three disjoint
   branches H2 (0RB), H3 (1RB staying in {0, 1}), and H4 (1RB entering state 2).
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H3_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- `𝗭𝗙𝗖` non-halting certification for non-halting 6-state pruned tables supported solely on
`{(0, 0), (1, 0)}` (the 9 degenerate depth-1 and depth-2 blank-tape runners/oscillators). -/
def H1 : Prop := ∀ P : Machine (Fin 2) (Fin 6),
  (∃ q₁ a₀, (q₁ = 0 ∨ q₁ = 1) ∧ P 0 0 = some (some q₁, Stmt.write a₀ Dir.right)) →
  ¬ P.IsHalting →
  (∀ q a, a ≠ 0 ∨ (q ≠ 0 ∧ q ≠ 1) → P q a = none) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- `𝗭𝗙𝗖` non-halting certification for canonical pruned 6-state TNF branch `0RB` outside blank
runners/oscillators (`P 1 0 ∈ {1RA, 1LA, 1LB, 0RC, 1RC, 0LC, 1LC}`). -/
def H2 : Prop := ∀ P : Machine (Fin 2) (Fin 6),
  P 0 0 = some (some 1, Stmt.write 0 Dir.right) →
  (∃ q₂ b d, ((q₂ = 0 ∧ b = 1) ∨ (q₂ = 1 ∧ b = 1 ∧ d = Dir.left) ∨ q₂ = 2) ∧
    P 1 0 = some (some q₂, Stmt.write b d)) →
  ¬ P.IsHalting →
  (∀ q a out, P q a = some out →
    out.1 ≠ none ∧ ∃ j : ℕ, ∃ T : Tape (Fin 2),
      P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) →
  (∀ j : ℕ, ∀ q (T : Tape (Fin 2)),
    P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2),
      P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- `𝗭𝗙𝗖` non-halting certification for canonical pruned 6-state TNF branch `1RB` with step-2
transition into `{0, 1}` (`P 1 0 ∈ {0RA, 1RA, 0LA, 1LA, 0LB, 1LB}`). -/
def H3 : Prop := ∀ P : Machine (Fin 2) (Fin 6),
  P 0 0 = some (some 1, Stmt.write 1 Dir.right) →
  (∃ q₂ b d, (q₂ = 0 ∨ (q₂ = 1 ∧ d = Dir.left)) ∧
    P 1 0 = some (some q₂, Stmt.write b d)) →
  ¬ P.IsHalting →
  (∀ q a out, P q a = some out →
    out.1 ≠ none ∧ ∃ j : ℕ, ∃ T : Tape (Fin 2),
      P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) →
  (∀ j : ℕ, ∀ q (T : Tape (Fin 2)),
    P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2),
      P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- `𝗭𝗙𝗖` non-halting certification for canonical pruned 6-state TNF branch `1RB` entering
canonical state `2` at step 2 (`P 1 0 ∈ {0RC, 1RC, 0LC, 1LC}`). -/
def H4 : Prop := ∀ P : Machine (Fin 2) (Fin 6),
  P 0 0 = some (some 1, Stmt.write 1 Dir.right) →
  (∃ b d, P 1 0 = some (some 2, Stmt.write b d)) →
  ¬ P.IsHalting →
  (∀ q a out, P q a = some out →
    out.1 ≠ none ∧ ∃ j : ℕ, ∃ T : Tape (Fin 2),
      P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) →
  (∀ j : ℕ, ∀ q (T : Tape (Fin 2)),
    P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2),
      P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

section Helpers

private lemma head_default_fin2 : (default : ListBlank (Fin 2)).head = (0 : Fin 2) := rfl
private lemma tail_default_fin2 : (default : ListBlank (Fin 2)).tail = (default : ListBlank (Fin 2)) := rfl

private lemma step1_state1_right (P : Machine (Fin 2) (Fin 6)) (a₀ : Fin 2)
    (h00 : P 0 0 = some (some 1, Stmt.write a₀ Dir.right)) :
    P.multiStep (Machine.init []) 1 =
      some ⟨some 1, ⟨0, (default : ListBlank (Fin 2)).cons a₀, default⟩⟩ := by
  have hhead : (Tape.mk₁ ([] : List (Fin 2))).head = (0 : Fin 2) := rfl
  have hdef : (default : Fin 6) = (0 : Fin 6) := rfl
  simp only [Machine.multiStep_one, Machine.step, Machine.init, hdef, hhead, h00, Option.map_some]
  rfl

private lemma prune_from_trace (P : Machine (Fin 2) (Fin 6))
    (hused : ∀ q a out, P q a = some out →
      out.1 ≠ none ∧ ∃ j : ℕ, ∃ T : Tape (Fin 2),
        P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a)
    (htrace : ∀ j : ℕ, ∀ q (T : Tape (Fin 2)),
      P.multiStep (Machine.init []) j = some ⟨some q, T⟩ → (q = 0 ∨ q = 1) ∧ T.head = 0) :
    ∀ q a, a ≠ 0 ∨ (q ≠ 0 ∧ q ≠ 1) → P q a = none := by
  intro q a hbad
  cases hp : P q a with
  | none => rfl
  | some out =>
    obtain ⟨_, j, T, hj, hhead⟩ := hused q a out hp
    obtain ⟨hq01, hT0⟩ := htrace j q T hj
    have ha0 : a = 0 := hhead.symm.trans hT0
    rcases hbad with ha | ⟨hne0, hne1⟩
    · exact absurd ha0 ha
    · rcases hq01 with rfl | rfl
      · exact absurd rfl hne0
      · exact absurd rfl hne1

private lemma trace_0R0 (P : Machine (Fin 2) (Fin 6)) (a₀ : Fin 2)
    (h00 : P 0 0 = some (some 0, Stmt.write a₀ Dir.right)) :
    ∀ j : ℕ, P.multiStep (Machine.init []) j =
      some ⟨some 0, ⟨0, ListBlank.append (List.replicate j a₀) default, default⟩⟩ := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Machine.multiStep_succ, ih]
    simp only [Option.bind_some, Machine.step, h00, Option.map_some, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
    rfl

private lemma trace_right_B (P : Machine (Fin 2) (Fin 6)) (a₀ b : Fin 2)
    (h00 : P 0 0 = some (some 1, Stmt.write a₀ Dir.right))
    (h10 : P 1 0 = some (some 1, Stmt.write b Dir.right)) :
    ∀ n : ℕ, P.multiStep (Machine.init []) (n + 1) =
      some ⟨some 1, ⟨0, ListBlank.append (List.replicate n b) ((default : ListBlank (Fin 2)).cons a₀), default⟩⟩ := by
  intro n
  induction n with
  | zero => exact step1_state1_right P a₀ h00
  | succ n ih =>
    rw [Machine.multiStep_succ, ih]
    simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
    rfl

private lemma trace_left_zero_B (P : Machine (Fin 2) (Fin 6))
    (h00 : P 0 0 = some (some 1, Stmt.write 0 Dir.right))
    (h10 : P 1 0 = some (some 1, Stmt.write 0 Dir.left)) :
    ∀ n : ℕ, P.multiStep (Machine.init []) (n + 2) =
      some ⟨some 1, ⟨0, default, ListBlank.append (List.replicate (n + 1) 0) default⟩⟩ := by
  have h1 := step1_state1_right P 0 h00
  have h2 : P.multiStep (Machine.init []) 2 =
      some ⟨some 1, ⟨0, default, (default : ListBlank (Fin 2)).cons 0⟩⟩ := by
    rw [Machine.multiStep_succ, h1]
    simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
      ListBlank.head_cons, ListBlank.tail_cons]
  intro n
  induction n with
  | zero => exact h2
  | succ n ih =>
    change P.multiStep (Machine.init []) ((n + 2) + 1) = _
    rw [Machine.multiStep_succ, ih]
    simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
      head_default_fin2, tail_default_fin2]
    rfl

private lemma trace_alt_right (P : Machine (Fin 2) (Fin 6))
    (h00 : P 0 0 = some (some 1, Stmt.write 0 Dir.right))
    (h10 : P 1 0 = some (some 0, Stmt.write 0 Dir.right)) :
    ∀ n : ℕ,
      P.multiStep (Machine.init []) (2 * n) =
        some ⟨some 0, ⟨0, ListBlank.append (List.replicate (2 * n) 0) default, default⟩⟩ ∧
      P.multiStep (Machine.init []) (2 * n + 1) =
        some ⟨some 1, ⟨0, ListBlank.append (List.replicate (2 * n + 1) 0) default, default⟩⟩ := by
  intro n
  induction n with
  | zero => exact ⟨rfl, by simpa using step1_state1_right P 0 h00⟩
  | succ n ih =>
    obtain ⟨_, ih1⟩ := ih
    have heven : P.multiStep (Machine.init []) (2 * (n + 1)) =
        some ⟨some 0, ⟨0, ListBlank.append (List.replicate (2 * (n + 1)) 0) default, default⟩⟩ := by
      change P.multiStep (Machine.init []) ((2 * n + 1) + 1) = _
      rw [Machine.multiStep_succ, ih1]
      simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
        head_default_fin2, tail_default_fin2]
      rfl
    have hodd : P.multiStep (Machine.init []) (2 * (n + 1) + 1) =
        some ⟨some 1, ⟨0, ListBlank.append (List.replicate (2 * (n + 1) + 1) 0) default, default⟩⟩ := by
      rw [Machine.multiStep_succ, heven]
      simp only [Option.bind_some, Machine.step, h00, Option.map_some, Tape.write, Tape.move,
        head_default_fin2, tail_default_fin2]
      rfl
    exact ⟨heven, hodd⟩

private lemma trace_oscillator (P : Machine (Fin 2) (Fin 6))
    (h00 : P 0 0 = some (some 1, Stmt.write 0 Dir.right))
    (h10 : P 1 0 = some (some 0, Stmt.write 0 Dir.left)) :
    ∀ n : ℕ,
      P.multiStep (Machine.init []) (2 * n + 1) =
        some ⟨some 1, ⟨0, (default : ListBlank (Fin 2)).cons 0, default⟩⟩ ∧
      P.multiStep (Machine.init []) (2 * n + 2) =
        some ⟨some 0, ⟨0, default, (default : ListBlank (Fin 2)).cons 0⟩⟩ := by
  intro n
  induction n with
  | zero =>
    have s1 := step1_state1_right P 0 h00
    have s2 : P.multiStep (Machine.init []) 2 =
        some ⟨some 0, ⟨0, default, (default : ListBlank (Fin 2)).cons 0⟩⟩ := by
      rw [Machine.multiStep_succ, s1]
      simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
        ListBlank.head_cons, ListBlank.tail_cons]
    exact ⟨s1, s2⟩
  | succ n ih =>
    obtain ⟨_, ih2⟩ := ih
    have s1 : P.multiStep (Machine.init []) (2 * (n + 1) + 1) =
        some ⟨some 1, ⟨0, (default : ListBlank (Fin 2)).cons 0, default⟩⟩ := by
      change P.multiStep (Machine.init []) ((2 * n + 2) + 1) = _
      rw [Machine.multiStep_succ, ih2]
      simp only [Option.bind_some, Machine.step, h00, Option.map_some, Tape.write, Tape.move,
        ListBlank.head_cons, ListBlank.tail_cons]
    have s2 : P.multiStep (Machine.init []) (2 * (n + 1) + 2) =
        some ⟨some 0, ⟨0, default, (default : ListBlank (Fin 2)).cons 0⟩⟩ := by
      change P.multiStep (Machine.init []) ((2 * (n + 1) + 1) + 1) = _
      rw [Machine.multiStep_succ, s1]
      simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
        ListBlank.head_cons, ListBlank.tail_cons]
    exact ⟨s1, s2⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_improved_R2.H3 := by
  intro h1 h2 h3 h4 P hstart hnh hused hord
  obtain ⟨q₁, a₀, hq₁, h00⟩ := hstart
  rcases hq₁ with rfl | rfl
  · refine h1 P ⟨0, a₀, Or.inl rfl, h00⟩ hnh (prune_from_trace P hused ?_)
    intro j q T hj
    rw [trace_0R0 P a₀ h00 j] at hj
    injection hj with hcfg
    injection hcfg with hq hT
    exact ⟨Or.inl (Option.some.inj hq.symm), by rw [← hT]⟩
  · have hs1 := step1_state1_right P a₀ h00
    cases h10 : P 1 0 with
    | none =>
      exfalso
      apply hnh
      refine (Machine.isHalting_iff_exists_haltsAt P).mpr ⟨1, ?_⟩
      unfold Machine.HaltsAfter
      rw [Machine.multiStep_succ, hs1]
      simp [Machine.step, h10]
    | some entry =>
      obtain ⟨qOpt, b, d⟩ := entry
      cases qOpt with
      | none =>
        exfalso
        exact (hused 1 0 (none, Stmt.write b d) h10).1 rfl
      | some q₂ =>
        have hs2 : P.multiStep (Machine.init []) 2 =
            some ⟨some q₂, ((⟨0, (default : ListBlank (Fin 2)).cons a₀, default⟩ : Tape (Fin 2)).write b).move d⟩ := by
          rw [Machine.multiStep_succ, hs1]
          simp [Machine.step, h10]
        have hq₂_cases : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 := by
          by_contra hgt
          have h2lt : (2 : Fin 6) < q₂ := by
            fin_cases q₂ <;> simp at hgt <;> decide
          obtain ⟨i, hi2, U, hiU⟩ := hord 2 q₂ _ hs2 2 h2lt
          have hi_cases : i = 0 ∨ i = 1 := by omega
          rcases hi_cases with rfl | rfl
          · simp [Machine.init, Fin.default_eq_zero] at hiU
          · rw [hs1] at hiU
            injection hiU with hcfg
            injection hcfg with hq _
            exact absurd (Option.some.inj hq) (by decide)
        fin_cases a₀
        · rcases hq₂_cases with rfl | rfl | rfl
          · fin_cases b
            · cases d with
              | left =>
                refine h1 P ⟨1, 0, Or.inr rfl, h00⟩ hnh (prune_from_trace P hused ?_)
                intro j q T hj
                rcases j with _ | m
                · simp only [Machine.multiStep_zero, Machine.init, Fin.default_eq_zero,
                    Option.some.injEq, Cfg.mk.injEq] at hj
                  rcases hj with ⟨hq, hT⟩
                  exact ⟨Or.inl hq.symm, by rw [← hT]; rfl⟩
                · rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
                  · rw [show n + n + 1 = 2 * n + 1 by omega, (trace_oscillator P h00 h10 n).1] at hj
                    injection hj with hcfg; injection hcfg with hq hT
                    exact ⟨Or.inr (Option.some.inj hq.symm), by rw [← hT]⟩
                  · rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, (trace_oscillator P h00 h10 n).2] at hj
                    injection hj with hcfg; injection hcfg with hq hT
                    exact ⟨Or.inl (Option.some.inj hq.symm), by rw [← hT]⟩
              | right =>
                refine h1 P ⟨1, 0, Or.inr rfl, h00⟩ hnh (prune_from_trace P hused ?_)
                intro j q T hj
                rcases Nat.even_or_odd j with ⟨n, rfl⟩ | ⟨n, rfl⟩
                · rw [show n + n = 2 * n by omega, (trace_alt_right P h00 h10 n).1] at hj
                  injection hj with hcfg; injection hcfg with hq hT
                  exact ⟨Or.inl (Option.some.inj hq.symm), by rw [← hT]⟩
                · rw [(trace_alt_right P h00 h10 n).2] at hj
                  injection hj with hcfg; injection hcfg with hq hT
                  exact ⟨Or.inr (Option.some.inj hq.symm), by rw [← hT]⟩
            · exact h2 P h00 ⟨0, 1, d, Or.inl ⟨rfl, rfl⟩, h10⟩ hnh hused hord
          · cases d with
            | right =>
              refine h1 P ⟨1, 0, Or.inr rfl, h00⟩ hnh (prune_from_trace P hused ?_)
              intro j q T hj
              rcases j with _ | n
              · simp only [Machine.multiStep_zero, Machine.init, Fin.default_eq_zero,
                  Option.some.injEq, Cfg.mk.injEq] at hj
                rcases hj with ⟨hq, hT⟩
                exact ⟨Or.inl hq.symm, by rw [← hT]; rfl⟩
              · rw [trace_right_B P 0 b h00 h10 n] at hj
                injection hj with hcfg; injection hcfg with hq hT
                exact ⟨Or.inr (Option.some.inj hq.symm), by rw [← hT]⟩
            | left =>
              fin_cases b
              · refine h1 P ⟨1, 0, Or.inr rfl, h00⟩ hnh (prune_from_trace P hused ?_)
                intro j q T hj
                rcases j with _ | _ | n
                · simp only [Machine.multiStep_zero, Machine.init, Fin.default_eq_zero,
                    Option.some.injEq, Cfg.mk.injEq] at hj
                  rcases hj with ⟨hq, hT⟩
                  exact ⟨Or.inl hq.symm, by rw [← hT]; rfl⟩
                · rw [hs1] at hj
                  injection hj with hcfg; injection hcfg with hq hT
                  exact ⟨Or.inr (Option.some.inj hq.symm), by rw [← hT]⟩
                · rw [trace_left_zero_B P h00 h10 n] at hj
                  injection hj with hcfg; injection hcfg with hq hT
                  exact ⟨Or.inr (Option.some.inj hq.symm), by rw [← hT]⟩
              · exact h2 P h00 ⟨1, 1, Dir.left, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), h10⟩ hnh hused hord
          · exact h2 P h00 ⟨2, b, d, Or.inr (Or.inr rfl), h10⟩ hnh hused hord
        · rcases hq₂_cases with rfl | rfl | rfl
          · exact h3 P h00 ⟨0, b, d, Or.inl rfl, h10⟩ hnh hused hord
          · cases d with
            | right =>
              refine h1 P ⟨1, 1, Or.inr rfl, h00⟩ hnh (prune_from_trace P hused ?_)
              intro j q T hj
              rcases j with _ | n
              · simp only [Machine.multiStep_zero, Machine.init, Fin.default_eq_zero,
                  Option.some.injEq, Cfg.mk.injEq] at hj
                rcases hj with ⟨hq, hT⟩
                exact ⟨Or.inl hq.symm, by rw [← hT]; rfl⟩
              · rw [trace_right_B P 1 b h00 h10 n] at hj
                injection hj with hcfg; injection hcfg with hq hT
                exact ⟨Or.inr (Option.some.inj hq.symm), by rw [← hT]⟩
            | left =>
              exact h3 P h00 ⟨1, b, Dir.left, Or.inr ⟨rfl, rfl⟩, h10⟩ hnh hused hord
          · exact h4 P h00 ⟨b, d, h10⟩ hnh hused hord

end OMA.R_Constant14_c14_lower_bound_improved_R2_H3_R1
