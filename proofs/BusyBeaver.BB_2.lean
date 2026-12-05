import FormalConjectures.Wikipedia.BusyBeaver

-- Problem: Busy Beaver — BB 2 (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/BusyBeaver.lean:79 (declaration BusyBeaver.BB_2)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5 (first solve: @ldy985)
--
-- Strategy. Fix equivalences of the candidate's symbol and state types with `Bool` that send the
-- defaults to `false`, and read the candidate's table through them as a table `E` on `Bool`. A small
-- abstract interpretation runs on `E` directly: an abstract configuration records the state (or the
-- halt state), the head symbol, and for each side of the tape its first cell plus whether the rest
-- is blank. Configurations carry a step budget `k` that counts down from `s` and stops at 0. A list
-- `S` of such pairs is accepted when it contains the start, is closed under abstract steps, and an
-- abstract configuration that can halt only appears with budget `k > 0`. Then every run that halts
-- does so within `s` steps. For each of the 13^4 tables the kernel finds and checks such a list,
-- with `s = 0` (the machine never halts) or `s = 7` (it halts within 7 steps). The champion
-- 1RB1LB_1LA1RZ halts after exactly 6.

open Turing BusyBeaver Machine

namespace OMA

abbrev Code := Option (Option Bool × Stmt Bool)
abbrev Side := Option (Bool × Bool)
abbrev ACfg := Option Bool × Side × Bool × Side

variable (E : Bool → Bool → Code)

/-- The side of a blank tape: first cell blank, rest blank. -/
def bl : Side := some (false, true)
def push (w : Bool) (s : Side) : Side := some (w, s == bl)
def pop : Side → List (Bool × Side)
  | some (b, t) => [(b, cond t bl none)]
  | _ => [(false, none), (true, none)]

/-- One abstract step: `none` when the configuration halts, else the possible successors. -/
def astep : ACfg → Option (List ACfg)
  | (some q, L, h, R) => (E q h).map fun
    | (q', ⟨w, .right⟩) => (pop R).map fun p => (q', push w L, p)
    | (q', ⟨w, .left⟩) => (pop L).map fun p => (q', p.2, p.1, push w R)
  | _ => none

def a0 : ACfg := (some false, bl, false, bl)

/-- Untrusted search for a closed list of budgeted abstract configurations. -/
def bfs : ℕ → List (ℕ × ACfg) → List (ℕ × ACfg) → List (ℕ × ACfg)
  | n + 1, (k, c) :: t, S =>
    let N := (((astep E c).getD []).map ((k - 1, ·))).filter (!S.contains ·)
    bfs n (N ++ t) (N ++ S)
  | _, _, S => S

/-- Trusted check: start included, closed, halting only with budget left. -/
def check (s : ℕ) (S : List (ℕ × ACfg)) : Bool := S.contains (s, a0) &&
  S.all fun (k, c) => (astep E c).elim (0 < k) fun l => l.all fun x => S.contains (k - 1, x)

def ok : Bool := [0, 7].any fun s => check E s (bfs E 30 [(s, a0)] [(s, a0)])

def allE : List Code :=
  none :: [none, some false, some true].flatMap fun q =>
    [false, true].flatMap fun w => [Dir.left, Dir.right].map fun d => some (q, ⟨w, d⟩)

lemma mem (e : Code) : e ∈ allE := by
  rcases e with _ | ⟨_ | _ | _, _ | _, _ | _⟩ <;> simp [allE]

lemma big : ∀ a ∈ allE, ∀ b ∈ allE, ∀ c ∈ allE, ∀ d ∈ allE, ok fun q x => cond q (cond x d c) (cond x b a) := by
  decide +kernel

lemma ok_all : ok E := by
  have : E = fun q x => cond q (cond x (E true true) (E true false)) (cond x (E false true) (E false false)) := by
    funext q x; cases q <;> cases x <;> rfl
  rw [this]; exact big _ (mem _) _ (mem _) _ (mem _) _ (mem _)

lemma ex (α : Type) [Fintype α] [Inhabited α] (h : Fintype.card α = 2) : ∃ e : α ≃ Bool, e default = false :=
  ⟨(Fintype.equivOfCardEq (h.trans rfl)).trans (Equiv.swap _ false), Equiv.swap_apply_left _ _⟩

/-- The champion 1RB1LB_1LA1RZ, with A = `false` and B = `true`. -/
def cm : Machine Bool Bool := fun q a => some (if q && a then none else some !q, ⟨true, cond (q == a) .right .left⟩)

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {eΓ : Γ ≃ Bool} {eΛ : Λ ≃ Bool}

def gam (eΓ : Γ ≃ Bool) : Side → ListBlank Γ → Prop
  | some (b, t), l => eΓ l.head = b ∧ (t → l.tail = default)
  | _, _ => True

def gamC (eΓ : Γ ≃ Bool) (eΛ : Λ ≃ Bool) (a : ACfg) (c : Cfg Γ Λ) : Prop :=
  c.q.map eΛ = a.1 ∧ gam eΓ a.2.1 c.tape.left ∧ eΓ c.tape.head = a.2.2.1 ∧ gam eΓ a.2.2.2 c.tape.right

/-- The candidate's table read through the two equivalences. -/
def conj (eΓ : Γ ≃ Bool) (eΛ : Λ ≃ Bool) (M : Machine Γ Λ) (q a : Bool) : Code :=
  (M (eΛ.symm q) (eΓ.symm a)).map fun p => (p.1.map eΛ, ⟨eΓ p.2.1, p.2.2⟩)

variable (hΓ : eΓ default = false)
include hΓ

lemma gp {s : Side} {l : ListBlank Γ} (a : Γ) (h : gam eΓ s l) : gam eΓ (push (eΓ a) s) (l.cons a) := by
  refine ⟨by simp, fun e => ?_⟩
  obtain rfl : s = bl := by simpa [push] using e
  rw [ListBlank.tail_cons, ← ListBlank.cons_head_tail l, eΓ.injective (h.1.trans hΓ.symm), h.2 rfl]
  exact ListBlank.cons_head_tail default

lemma gq {s : Side} {l : ListBlank Γ} (h : gam eΓ s l) : ∃ p ∈ pop s, eΓ l.head = p.1 ∧ gam eΓ p.2 l.tail := by
  rcases s with _ | ⟨b, _ | _⟩
  · exact ⟨(eΓ l.head, none), by cases eΓ l.head <;> simp [pop], rfl, trivial⟩
  · exact ⟨(b, none), by simp [pop], h.1, trivial⟩
  · exact ⟨(b, bl), by simp [pop], h.1, by rw [h.2 rfl]; exact ⟨hΓ, fun _ => rfl⟩⟩

/-- Soundness of one abstract step. -/
lemma sound (M : Machine Γ Λ) (a : ACfg) (c : Cfg Γ Λ) (h : gamC eΓ eΛ a c) :
    (astep (conj eΓ eΛ M) a).elim (M.step c = none) fun l => ∃ c', M.step c = some c' ∧ ∃ a' ∈ l, gamC eΓ eΛ a' c' := by
  obtain ⟨_, L, _, R⟩ := a
  obtain ⟨_ | q, T⟩ := c
  · obtain ⟨⟨⟩, -⟩ := h
    rfl
  obtain ⟨⟨⟩, hL, rfl, hR⟩ := h
  rcases hM : M q T.head with _ | ⟨q', w, _ | _⟩
  · simp [astep, conj, hM, Machine.step]
  all_goals simp only [astep, conj, Option.map_some, Equiv.symm_apply_apply, hM, Option.elim, step]
  · obtain ⟨p, hp, h1, h2⟩ := gq hΓ hL
    exact ⟨_, rfl, _, List.mem_map.2 ⟨p, hp, rfl⟩, rfl, h2, h1, gp hΓ w hR⟩
  · obtain ⟨p, hp, h1, h2⟩ := gq hΓ hR
    exact ⟨_, rfl, _, List.mem_map.2 ⟨p, hp, rfl⟩, rfl, gp hΓ w hL, h1, h2⟩

/-- A checked list bounds the halting time: either the run is still alive at step `n` and sits
in the list with budget `s - n`, or it has halted by step `s`. -/
lemma main (M : Machine Γ Λ) (hΛ : eΛ default = false) {s S} (hS : check (conj eΓ eΛ M) s S) (n : ℕ) :
    (M.multiStep (init []) n).elim (M.multiStep (init []) s = none) fun c => ∃ a, (s - n, a) ∈ S ∧ gamC eΓ eΛ a c := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hS
  induction n with
  | zero => exact ⟨a0, hS.1, congrArg some hΛ, ⟨hΓ, fun _ => rfl⟩, hΓ, hΓ, fun _ => rfl⟩
  | succ n ih =>
    rw [multiStep_succ]
    rcases h : M.multiStep (init []) n with _ | c <;> rw [h] at ih
    · exact ih
    obtain ⟨a, ha, hg⟩ := ih
    have h2 := hS.2 _ ha
    have h3 := sound hΓ M a c hg
    rcases e : astep (conj eΓ eΛ M) a with _ | l <;> simp only [e, Option.elim, List.all_eq_true, List.contains_iff_mem] at h2 h3
    · simp only [Option.bind_some, h3, Option.elim]
      exact multiStep_eq_none_mono (by rw [multiStep_succ, h, Option.bind_some, h3]) (by simp at h2; omega)
    · obtain ⟨c', h4, a', h5, h6⟩ := h3
      simp only [Option.bind_some, h4, Option.elim]
      exact ⟨a', h2 a' h5, h6⟩

end OMA

theorem OMA.solution : type_of% @BusyBeaver.BB_2 := by
  refine IsGreatest.csSup_eq ⟨⟨⟨Bool, Bool, _, rfl, ⟨false⟩, _, rfl, ⟨false⟩, cm,
    (isHalting_iff_exists_haltsAt _).2 ⟨6, rfl⟩⟩, haltingNumber_def cm 6 ⟨_, rfl⟩ rfl⟩, ?_⟩
  rintro _ ⟨C, hC⟩
  obtain ⟨eΓ, hΓ⟩ := ex _ C.Γ_card
  obtain ⟨eΛ, hΛ⟩ := ex _ C.Λ_card
  obtain ⟨n, h⟩ := (isHalting_iff_exists_haltsAt _).1 C.M_isHalting
  obtain ⟨s, hs, h'⟩ := List.any_eq_true.1 (ok_all (conj eΓ eΛ C.M))
  have := main hΓ C.M hΛ h' (n + 1)
  rw [h] at this
  have : C.M.haltingNumber ≤ (6 : ℕ) := sInf_le ⟨6, multiStep_eq_none_mono this (show s ≤ 7 by simp at hs; omega), rfl⟩
  rw [hC] at this
  exact_mod_cast this
