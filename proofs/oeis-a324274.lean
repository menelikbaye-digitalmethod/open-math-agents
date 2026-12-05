import OMAStatements.S_oeis_a324274
import Mathlib.Tactic.Ring

/-!
# Proof of OEIS A324274: Infinite greedy pawn walks

Conjecture by Jan Koornstra (OEIS A324274 / A324273).
Formal statement by @ddanila (PR #118410).
The top-row 4-step periodicity for `Infinite (1, 0)` builds on the block lemma
posted by @liquidk (desk note #585341).
Complete classification and Lean 4 formalization by @bdolan02.
-/

namespace OMA.A324274Proof

open OMA.S_oeis_a324274

/-! ## Multi-step runner -/

def steps : State → ℕ → Option State
  | st, 0 => some st
  | st, n + 1 => (steps st n).bind advance

lemma run_eq_steps (p : Square) (n : ℕ) : run p n = steps (p, {p}) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, steps, ih]

lemma steps_add (st : State) (m n : ℕ) :
    steps st (m + n) = (steps st m).bind (fun st' => steps st' n) := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    rw [← Nat.add_assoc, steps, ih]
    cases steps st m <;> rfl

lemma steps_succ_left {st st' : State} (h : advance st = some st') (n : ℕ) :
    steps st (n + 1) = steps st' n := by
  rw [Nat.add_comm, steps_add]
  simp [steps, h]

lemma steps_trans {st st1 st2 : State} {m n : ℕ}
    (h1 : steps st m = some st1) (h2 : steps st1 n = some st2) :
    steps st (m + n) = some st2 := by
  rw [steps_add, h1]; exact h2

lemma steps_none_trans {st st1 : State} {m n : ℕ}
    (h1 : steps st m = some st1) (h2 : steps st1 n = none) :
    steps st (m + n) = none := by
  rw [steps_add, h1]; exact h2

lemma not_infinite_of_steps_none {p : Square} {t k : ℕ} {st : State}
    (ht : run p t = some st) (hk : steps st k = none) : ¬ Infinite p := by
  intro hinf
  have h1 := hinf (t + k)
  have hrun : run p (t + k) = none := by
    rw [run_eq_steps, steps_add, ← run_eq_steps, ht]
    simpa using hk
  simp [squareAt, hrun] at h1

/-! ## Parity periodicity of `label` -/

lemma label_4q_left (q r y : ℕ) : label (4 * q + r, y) % 2 = label (r, y) % 2 := by
  simp only [label]
  have h : (4 * q + r + y) * (4 * q + r + y + 1) =
      4 * (4 * q * q + 2 * q * (r + y) + q) + (r + y) * (r + y + 1) := by ring
  rw [h]
  omega

lemma label_4q_right (x q r : ℕ) : label (x, 4 * q + r) % 2 = label (x, r) % 2 := by
  simp only [label]
  have h : (x + (4 * q + r)) * (x + (4 * q + r) + 1) =
      4 * (4 * q * q + 2 * q * (x + r) + q) + (x + r) * (x + r + 1) := by ring
  rw [h]
  omega

lemma label_step_up2 (x y : ℕ) (hy : 2 ≤ y) :
    label (x, y - 2) % 2 ≠ label (x, y) % 2 := by
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 2 := ⟨y - 2, by omega⟩
  simp only [label, Nat.add_sub_cancel]
  have h : (x + (y' + 2)) * (x + (y' + 2) + 1) =
      (x + y') * (x + y' + 1) + 2 * (2 * (x + y') + 3) := by ring
  rw [h]
  omega

lemma label_step_up1 (x y : ℕ) (hy : 1 ≤ y) :
    (label (x, y - 1) % 2 ≠ label (x, y) % 2) ↔ (x + y) % 2 = 0 := by
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  simp only [label, Nat.add_sub_cancel]
  have h : (x + (y' + 1)) * (x + (y' + 1) + 1) =
      (x + y') * (x + y' + 1) + 2 * (x + y' + 1) := by ring
  rw [h]
  omega

lemma label_step_left1 (x y : ℕ) (hx : 1 ≤ x) :
    (label (x - 1, y) % 2 ≠ label (x, y) % 2) ↔ (x + y) % 2 = 1 := by
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  simp only [label, Nat.add_sub_cancel]
  have h : (x' + 1 + y) * (x' + 1 + y + 1) =
      (x' + y) * (x' + y + 1) + 2 * (x' + y + 1) := by ring
  rw [h]
  omega

/-! ## Generic single-step transition lemmas -/

lemma adv_up {x y d : ℕ} (S : Finset Square)
    (hd : 1 + label (x, y) % 2 = d) (hy : d ≤ y)
    (hp : label (x, y - d) % 2 ≠ label (x, y) % 2) (hn : (x, y - d) ∉ S) :
    advance ((x, y), S) = some ((x, y - d), insert (x, y - d) S) := by
  simp [advance, destinations, hd, hy, hp, hn]

lemma adv_left {x y d : ℕ} (S : Finset Square)
    (hd : 1 + label (x, y) % 2 = d)
    (hup : d ≤ y → label (x, y - d) % 2 = label (x, y) % 2 ∨ (x, y - d) ∈ S)
    (hx : d ≤ x)
    (hp : label (x - d, y) % 2 ≠ label (x, y) % 2) (hn : (x - d, y) ∉ S) :
    advance ((x, y), S) = some ((x - d, y), insert (x - d, y) S) := by
  by_cases hy : d ≤ y
  · rcases hup hy with heq | hmem
    · simp [advance, destinations, hd, hy, heq, hx, hp, hn]
    · simp [advance, destinations, hd, hy, hmem, hx, hp, hn]
  · simp [advance, destinations, hd, hy, hx, hp, hn]

lemma adv_right {x y d : ℕ} (S : Finset Square)
    (hd : 1 + label (x, y) % 2 = d)
    (hup : d ≤ y → label (x, y - d) % 2 = label (x, y) % 2 ∨ (x, y - d) ∈ S)
    (hl : d ≤ x → label (x - d, y) % 2 = label (x, y) % 2 ∨ (x - d, y) ∈ S)
    (hp : label (x + d, y) % 2 ≠ label (x, y) % 2) (hn : (x + d, y) ∉ S) :
    advance ((x, y), S) = some ((x + d, y), insert (x + d, y) S) := by
  by_cases hy : d ≤ y <;> by_cases hx : d ≤ x
  · rcases hup hy with h1 | h1 <;> rcases hl hx with h2 | h2 <;>
      simp [advance, destinations, hd, hy, hx, h1, h2, hp, hn]
  · rcases hup hy with h1 | h1 <;>
      simp [advance, destinations, hd, hy, hx, h1, hp, hn]
  · rcases hl hx with h2 | h2 <;>
      simp [advance, destinations, hd, hy, hx, h2, hp, hn]
  · simp [advance, destinations, hd, hy, hx, hp, hn]

lemma adv_down {x y d : ℕ} (S : Finset Square)
    (hd : 1 + label (x, y) % 2 = d)
    (hup : d ≤ y → label (x, y - d) % 2 = label (x, y) % 2 ∨ (x, y - d) ∈ S)
    (hl : d ≤ x → label (x - d, y) % 2 = label (x, y) % 2 ∨ (x - d, y) ∈ S)
    (hr : label (x + d, y) % 2 = label (x, y) % 2 ∨ (x + d, y) ∈ S)
    (hp : label (x, y + d) % 2 ≠ label (x, y) % 2) (hn : (x, y + d) ∉ S) :
    advance ((x, y), S) = some ((x, y + d), insert (x, y + d) S) := by
  by_cases hy : d ≤ y <;> by_cases hx : d ≤ x
  · rcases hup hy with h1 | h1 <;> rcases hl hx with h2 | h2 <;> rcases hr with h3 | h3 <;>
      simp [advance, destinations, hd, hy, hx, h1, h2, h3, hp, hn]
  · rcases hup hy with h1 | h1 <;> rcases hr with h3 | h3 <;>
      simp [advance, destinations, hd, hy, hx, h1, h3, hp, hn]
  · rcases hl hx with h2 | h2 <;> rcases hr with h3 | h3 <;>
      simp [advance, destinations, hd, hy, hx, h2, h3, hp, hn]
  · rcases hr with h3 | h3 <;>
      simp [advance, destinations, hd, hy, hx, h3, hp, hn]

lemma adv_none {x y d : ℕ} (S : Finset Square)
    (hd : 1 + label (x, y) % 2 = d)
    (hup : d ≤ y → label (x, y - d) % 2 = label (x, y) % 2 ∨ (x, y - d) ∈ S)
    (hl : d ≤ x → label (x - d, y) % 2 = label (x, y) % 2 ∨ (x - d, y) ∈ S)
    (hr : label (x + d, y) % 2 = label (x, y) % 2 ∨ (x + d, y) ∈ S)
    (hdn : label (x, y + d) % 2 = label (x, y) % 2 ∨ (x, y + d) ∈ S) :
    advance ((x, y), S) = none := by
  by_cases hy : d ≤ y <;> by_cases hx : d ≤ x
  · rcases hup hy with h1 | h1 <;> rcases hl hx with h2 | h2 <;>
      rcases hr with h3 | h3 <;> rcases hdn with h4 | h4 <;>
      simp [advance, destinations, hd, hy, hx, h1, h2, h3, h4]
  · rcases hup hy with h1 | h1 <;> rcases hr with h3 | h3 <;> rcases hdn with h4 | h4 <;>
      simp [advance, destinations, hd, hy, hx, h1, h3, h4]
  · rcases hl hx with h2 | h2 <;> rcases hr with h3 | h3 <;> rcases hdn with h4 | h4 <;>
      simp [advance, destinations, hd, hy, hx, h2, h3, h4]
  · rcases hr with h3 | h3 <;> rcases hdn with h4 | h4 <;>
      simp [advance, destinations, hd, hy, hx, h3, h4]

/-! ## Sound local termination verifier -/

def findStep (ok : Square → Bool) (cur : Square) (vis : List Square) :
    List Square → Option (Option Square)
  | [] => some none
  | q :: rest =>
    if label q % 2 = label cur % 2 then
      findStep ok cur vis rest
    else if ok q then
      if vis.contains q then findStep ok cur vis rest
      else some (some q)
    else
      none

lemma findStep_sound (ok : Square → Bool) (cur : Square) (vis : List Square) (S : Finset Square)
    (hagree : ∀ q, ok q = true → (q ∈ S ↔ q ∈ vis)) :
    ∀ l : List Square, ∀ res : Option Square,
      findStep ok cur vis l = some res →
      l.find? (fun q => decide (label q % 2 ≠ label cur % 2 ∧ q ∉ S)) = res := by
  intro l
  induction l with
  | nil =>
    intro res h
    simp [findStep] at h
    subst h
    rfl
  | cons q rest ih =>
    intro res h
    simp only [findStep] at h
    by_cases hp : label q % 2 = label cur % 2
    · rw [if_pos hp] at h
      simp only [List.find?_cons]
      have hf : decide (label q % 2 ≠ label cur % 2 ∧ q ∉ S) = false := by simp [hp]
      rw [hf]
      exact ih res h
    · rw [if_neg hp] at h
      cases hok : ok q with
      | false => rw [hok] at h; simp at h
      | true =>
        rw [hok] at h
        simp only [↓reduceIte] at h
        have hmem := hagree q hok
        by_cases hv : vis.contains q = true
        · rw [if_pos hv] at h
          have hqv : q ∈ vis := by simpa using hv
          have hqs : q ∈ S := hmem.mpr hqv
          simp only [List.find?_cons]
          have hf : decide (label q % 2 ≠ label cur % 2 ∧ q ∉ S) = false := by simp [hqs]
          rw [hf]
          exact ih res h
        · rw [if_neg hv] at h
          have hqv : q ∉ vis := by simpa using hv
          have hqs : q ∉ S := fun hm => hqv (hmem.mp hm)
          have hres : res = some q := by simpa using h.symm
          subst hres
          simp only [List.find?_cons]
          have ht : decide (label q % 2 ≠ label cur % 2 ∧ q ∉ S) = true := by simp [hp, hqs]
          rw [ht]

def diesCheck (ok : Square → Bool) : ℕ → Square → List Square → Bool
  | 0, _, _ => false
  | fuel + 1, cur, vis =>
    match findStep ok cur vis (destinations cur) with
    | none => false
    | some none => true
    | some (some q) => diesCheck ok fuel q (q :: vis)

lemma diesCheck_sound (ok : Square → Bool) (fuel : ℕ) (cur : Square)
    (vis : List Square) (S : Finset Square)
    (hagree : ∀ q, ok q = true → (q ∈ S ↔ q ∈ vis))
    (h : diesCheck ok fuel cur vis = true) :
    ∃ k, steps (cur, S) k = none := by
  induction fuel generalizing cur vis S with
  | zero => simp [diesCheck] at h
  | succ fuel ih =>
    simp only [diesCheck] at h
    cases hfs : findStep ok cur vis (destinations cur) with
    | none => rw [hfs] at h; simp at h
    | some res =>
      rw [hfs] at h
      have hfind := findStep_sound ok cur vis S hagree (destinations cur) res hfs
      cases res with
      | none =>
        refine ⟨1, ?_⟩
        show Option.bind (some (cur, S)) advance = none
        rw [Option.bind_some, advance, hfind]
        rfl
      | some q =>
        have hadv : advance (cur, S) = some (q, insert q S) := by
          rw [advance, hfind]
          rfl
        have hagree' : ∀ r, ok r = true → (r ∈ insert q S ↔ r ∈ q :: vis) := by
          intro r hr
          simp [Finset.mem_insert, List.mem_cons, hagree r hr]
        obtain ⟨k, hk⟩ := ih q (q :: vis) (insert q S) hagree' h
        exact ⟨k + 1, by rw [steps_succ_left hadv, hk]⟩

/-! ## Phase 1: Interior descent -/

def InteriorInv (p : Square) (S : Finset Square) : Prop :=
  p ∈ S ∧ ∀ q ∈ S, q = p ∨ (p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ 1 ≤ q.1 ∧ 2 ≤ q.2 ∧ p.1 + p.2 < q.1 + q.2)

lemma interior_descent_aux : ∀ s : ℕ, ∀ p : Square, p.1 + p.2 = s →
    ∀ S : Finset Square, InteriorInv p S →
      ∃ t p₀ S₀, steps (p, S) t = some (p₀, S₀) ∧
        (p₀.1 = 0 ∨ p₀.2 = 0 ∨ p₀.2 = 1) ∧
        (∀ n < t, ∃ st, steps (p, S) n = some st ∧ 1 ≤ st.1.1 ∧ 2 ≤ st.1.2) ∧
        InteriorInv p₀ S₀ ∧
        (t = 0 → p₀ = p ∧ S₀ = S) ∧
        (0 < t → ¬ (p₀.1 = 0 ∧ p₀.2 ≤ 1)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro p hs S hinv
    by_cases hbd : p.1 = 0 ∨ p.2 = 0 ∨ p.2 = 1
    · exact ⟨0, p, S, rfl, hbd, fun n hn => absurd hn (Nat.not_lt_zero n), hinv,
        fun _ => ⟨rfl, rfl⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
    · have hx1 : 1 ≤ p.1 := by omega
      have hy2 : 2 ≤ p.2 := by omega
      obtain ⟨x, y⟩ := p
      obtain ⟨hself, hrest⟩ := hinv
      dsimp only at hs hx1 hy2 hself hrest
      have hstep : ∃ p' : Square, advance ((x, y), S) = some (p', insert p' S) ∧
          p'.1 ≤ x ∧ p'.2 ≤ y ∧ p'.1 + p'.2 < x + y ∧ ¬ (p'.1 = 0 ∧ p'.2 ≤ 1) := by
        by_cases hpar : label (x, y) % 2 = 1
        · refine ⟨(x, y - 2), ?_, le_rfl, by omega, by omega, by omega⟩
          apply adv_up (d := 2) S (by omega) hy2 (label_step_up2 x y hy2)
          intro hmem
          rcases hrest (x, y - 2) hmem with h1 | h2
          · simp at h1; omega
          · omega
        · have hpar0 : label (x, y) % 2 = 0 := by omega
          by_cases hsum : (x + y) % 2 = 0
          · refine ⟨(x, y - 1), ?_, le_rfl, by omega, by omega, by omega⟩
            apply adv_up (d := 1) S (by omega) (by omega) ((label_step_up1 x y (by omega)).mpr hsum)
            intro hmem
            rcases hrest (x, y - 1) hmem with h1 | h2
            · simp at h1; omega
            · omega
          · have hsum1 : (x + y) % 2 = 1 := by omega
            refine ⟨(x - 1, y), ?_, by omega, le_rfl, by omega, by omega⟩
            apply adv_left (d := 1) S (by omega)
            · intro _
              left
              by_contra hne
              have := (label_step_up1 x y (by omega)).mp hne
              omega
            · exact hx1
            · exact (label_step_left1 x y hx1).mpr hsum1
            · intro hmem
              rcases hrest (x - 1, y) hmem with h1 | h2
              · simp at h1; omega
              · omega
      obtain ⟨p', hadv, hpx, hpy, hlt, hncorner⟩ := hstep
      have hinv' : InteriorInv p' (insert p' S) := by
        refine ⟨Finset.mem_insert_self p' S, ?_⟩
        intro q hq
        rw [Finset.mem_insert] at hq
        rcases hq with rfl | hqS
        · left; rfl
        · right
          rcases hrest q hqS with rfl | ⟨h1, h2, h3, h4, h5⟩
          · exact ⟨hpx, hpy, hx1, hy2, hlt⟩
          · exact ⟨le_trans hpx h1, le_trans hpy h2, h3, h4, lt_trans hlt h5⟩
      obtain ⟨t, p₀, S₀, hsteps, hbd₀, hlt_t, hinv₀, ht0, htpos⟩ :=
        ih (p'.1 + p'.2) (by omega) p' rfl (insert p' S) hinv'
      refine ⟨t + 1, p₀, S₀, ?_, hbd₀, ?_, hinv₀, fun h => by omega, ?_⟩
      · rw [steps_succ_left hadv]; exact hsteps
      · intro n hn
        cases n with
        | zero => exact ⟨((x, y), S), rfl, hx1, hy2⟩
        | succ n =>
          rw [steps_succ_left hadv]
          exact hlt_t n (by omega)
      · intro _
        by_cases ht : t = 0
        · obtain ⟨rfl, _⟩ := ht0 ht
          exact hncorner
        · exact htpos (by omega)

lemma interior_descent (p : Square) :
    ∃ t p₀ S₀, run p t = some (p₀, S₀) ∧
      (p₀.1 = 0 ∨ p₀.2 = 0 ∨ p₀.2 = 1) ∧
      (∀ n < t, ∀ x : ℕ, squareAt p n ≠ some (x, 0)) ∧
      InteriorInv p₀ S₀ ∧
      (t = 0 → p₀ = p ∧ S₀ = {p}) ∧
      (0 < t → ¬ (p₀.1 = 0 ∧ p₀.2 ≤ 1)) := by
  have hinv : InteriorInv p {p} := ⟨Finset.mem_singleton_self p, fun q hq => Or.inl (Finset.mem_singleton.mp hq)⟩
  obtain ⟨t, p₀, S₀, hsteps, hbd, hlt, hinv₀, ht0, htpos⟩ :=
    interior_descent_aux (p.1 + p.2) p rfl {p} hinv
  refine ⟨t, p₀, S₀, ?_, hbd, ?_, hinv₀, ht0, htpos⟩
  · rw [run_eq_steps]; exact hsteps
  · intro n hn x hsq
    obtain ⟨st, hst, _, hy2⟩ := hlt n hn
    rw [← run_eq_steps] at hst
    simp [squareAt, hst] at hsq
    have : st.1.2 = 0 := by rw [hsq]
    omega

/-! ## Case A: Top-row right march from `(1, 0)` -/

lemma row0_right_block (q : ℕ) (S₀ : Finset Square)
    (h₀ : ∀ x : ℕ, (x, 0) ∈ S₀ ↔ x = 1) :
    ∃ S : Finset Square,
      steps ((1, 0), S₀) (4 * q) = some ((4 * q + 1, 0), S) ∧
      (∀ x : ℕ, (x, 0) ∈ S ↔ x < 4 * q ∨ x = 4 * q + 1) := by
  induction q with
  | zero =>
    refine ⟨S₀, rfl, ?_⟩
    intro x; simpa using h₀ x
  | succ q ih =>
    obtain ⟨S, hS, mem⟩ := ih
    have p0 : label (4 * q, 0) % 2 = 1 := (label_4q_left q 0 0).trans (by decide)
    have p1 : label (4 * q + 1, 0) % 2 = 0 := (label_4q_left q 1 0).trans (by decide)
    have p2 : label (4 * q + 2, 0) % 2 = 0 := (label_4q_left q 2 0).trans (by decide)
    have p3 : label (4 * q + 3, 0) % 2 = 1 := (label_4q_left q 3 0).trans (by decide)
    have p5 : label (4 * q + 5, 0) % 2 = 0 := (label_4q_left q 5 0).trans (by decide)
    let S1 := insert (4 * q, 0) S
    let S2 := insert (4 * q + 2, 0) S1
    let S3 := insert (4 * q + 3, 0) S2
    let S4 := insert (4 * q + 5, 0) S3
    have g1 : advance ((4 * q + 1, 0), S) = some ((4 * q, 0), S1) := by
      simpa [S1] using adv_left (x := 4 * q + 1) (y := 0) (d := 1) S (by omega)
        (fun h => by omega) (by omega) (by simpa [p0, p1]) (by simp [mem])
    have g2 : advance ((4 * q, 0), S1) = some ((4 * q + 2, 0), S2) := by
      apply adv_right (d := 2) S1 (by omega) (fun h => by omega)
      · intro _; right; apply Finset.mem_insert_of_mem; exact (mem _).mpr (Or.inl (by omega))
      · omega
      · simp [S1, mem]
    have g3 : advance ((4 * q + 2, 0), S2) = some ((4 * q + 3, 0), S3) := by
      apply adv_right (d := 1) S2 (by omega) (fun h => by omega)
      · intro _; left
        simpa [Nat.add_sub_cancel] using (show label (4 * q + 1, 0) % 2 = label (4 * q + 2, 0) % 2 by omega)
      · change label (4 * q + 3, 0) % 2 ≠ label (4 * q + 2, 0) % 2; omega
      · simp [S2, S1, mem]; omega
    have g4 : advance ((4 * q + 3, 0), S3) = some ((4 * q + 5, 0), S4) := by
      apply adv_right (d := 2) S3 (by omega) (fun h => by omega)
      · intro _; right
        simp only [S3, S2, S1, Finset.mem_insert]
        right; right; right
        exact (mem _).mpr (Or.inr (by omega))
      · change label (4 * q + 5, 0) % 2 ≠ label (4 * q + 3, 0) % 2; omega
      · simp [S3, S2, S1, mem]; omega
    refine ⟨S4, ?_, ?_⟩
    · rw [show 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 by omega]
      simp only [steps, hS, Option.bind_some, g1, g2, g3, g4]
    · intro x
      simp only [S4, S3, S2, S1, Finset.mem_insert, Prod.mk.injEq, and_true, mem]
      omega

def topPos (n : ℕ) : Square :=
  let q := n / 4
  match n % 4 with
  | 0 => (4 * q + 1, 0)
  | 1 => (4 * q, 0)
  | 2 => (4 * q + 2, 0)
  | _ => (4 * q + 3, 0)

lemma row0_right_pos (S₀ : Finset Square) (h₀ : ∀ x : ℕ, (x, 0) ∈ S₀ ↔ x = 1) (n : ℕ) :
    (steps ((1, 0), S₀) n).map Prod.fst = some (topPos n) := by
  set q := n / 4
  obtain ⟨S, hS, mem⟩ := row0_right_block q S₀ h₀
  have p0 : label (4 * q, 0) % 2 = 1 := (label_4q_left q 0 0).trans (by decide)
  have p1 : label (4 * q + 1, 0) % 2 = 0 := (label_4q_left q 1 0).trans (by decide)
  have p2 : label (4 * q + 2, 0) % 2 = 0 := (label_4q_left q 2 0).trans (by decide)
  have p3 : label (4 * q + 3, 0) % 2 = 1 := (label_4q_left q 3 0).trans (by decide)
  let S1 := insert (4 * q, 0) S
  let S2 := insert (4 * q + 2, 0) S1
  let S3 := insert (4 * q + 3, 0) S2
  have g1 : advance ((4 * q + 1, 0), S) = some ((4 * q, 0), S1) := by
    simpa [S1] using adv_left (x := 4 * q + 1) (y := 0) (d := 1) S (by omega)
      (fun h => by omega) (by omega) (by simp [p0, p1]) (by simp [mem])
  have g2 : advance ((4 * q, 0), S1) = some ((4 * q + 2, 0), S2) := by
    apply adv_right (d := 2) S1 (by omega) (fun h => by omega)
    · intro _; right; apply Finset.mem_insert_of_mem; exact (mem _).mpr (Or.inl (by omega))
    · omega
    · simp [S1, mem]
  have g3 : advance ((4 * q + 2, 0), S2) = some ((4 * q + 3, 0), S3) := by
    apply adv_right (d := 1) S2 (by omega) (fun h => by omega)
    · intro _; left
      simpa [Nat.add_sub_cancel] using (show label (4 * q + 1, 0) % 2 = label (4 * q + 2, 0) % 2 by omega)
    · change label (4 * q + 3, 0) % 2 ≠ label (4 * q + 2, 0) % 2; omega
    · simp [S2, S1, mem]; omega
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hq : n / 4 = q := rfl
  rcases hr with hr | hr | hr | hr
  · have hst : steps ((1, 0), S₀) n = some ((4 * q + 1, 0), S) := by
      rw [show n = 4 * q by omega]; exact hS
    simp [hst, topPos, hq, hr]
  · have hst : steps ((1, 0), S₀) n = some ((4 * q, 0), S1) := by
      rw [show n = 4 * q + 1 by omega]; simp [steps, hS, g1]
    simp [hst, topPos, hq, hr]
  · have hst : steps ((1, 0), S₀) n = some ((4 * q + 2, 0), S2) := by
      rw [show n = 4 * q + 2 by omega]; simp [steps, hS, g1, g2]
    simp [hst, topPos, hq, hr]
  · have hst : steps ((1, 0), S₀) n = some ((4 * q + 3, 0), S3) := by
      rw [show n = 4 * q + 3 by omega]; simp [steps, hS, g1, g2, g3]
    simp [hst, topPos, hq, hr]

lemma infinite_one_zero : Infinite (1, 0) := by
  intro n
  have h := row0_right_pos {(1, 0)} (by simp) n
  simp [squareAt, run_eq_steps, h]

/-! ## Case B: Column `x = 0` (`y₀ ≥ 1`) terminates -/

lemma col0_up_block : ∀ k : ℕ, ∀ S : Finset Square,
    (∀ y : ℕ, y < 4 * k + 1 → (0, y) ∉ S) →
    (∀ u v : ℕ, v ≤ 1 → ((u, v) ∈ S ↔ (u, v) = (0, 4 * k + 1))) →
    ∃ S' : Finset Square,
      steps ((0, 4 * k + 1), S) (4 * k) = some ((0, 1), S') ∧
      (∀ u v : ℕ, v ≤ 1 → ((u, v) ∈ S' ↔ (u, v) = (0, 1))) := by
  intro k
  induction k with
  | zero =>
    intro S _ hlow
    exact ⟨S, rfl, hlow⟩
  | succ k ih =>
    intro S hcol hlow
    have p1 : label (0, 4 * k + 1) % 2 = 1 := (label_4q_right 0 k 1).trans (by decide)
    have p2 : label (0, 4 * k + 2) % 2 = 0 := (label_4q_right 0 k 2).trans (by decide)
    have p3 : label (0, 4 * k + 3) % 2 = 0 := (label_4q_right 0 k 3).trans (by decide)
    have p4 : label (0, 4 * k + 4) % 2 = 1 := (label_4q_right 0 k 4).trans (by decide)
    have p5 : label (0, 4 * k + 5) % 2 = 1 := (label_4q_right 0 k 5).trans (by decide)
    have p13 : label (1, 4 * k + 3) % 2 = 0 := (label_4q_right 1 k 3).trans (by decide)
    let S1 := insert (0, 4 * k + 3) S
    let S2 := insert (0, 4 * k + 4) S1
    let S3 := insert (0, 4 * k + 2) S2
    let S4 := insert (0, 4 * k + 1) S3
    have g1 : advance ((0, 4 * k + 5), S) = some ((0, 4 * k + 3), S1) := by
      have := adv_up (x := 0) (y := 4 * k + 5) (d := 2) S (by omega) (by omega)
        (by rw [show 4 * k + 5 - 2 = 4 * k + 3 by omega]; omega)
        (by rw [show 4 * k + 5 - 2 = 4 * k + 3 by omega]; exact hcol _ (by omega))
      simpa [S1, show 4 * k + 5 - 2 = 4 * k + 3 by omega] using this
    have g2 : advance ((0, 4 * k + 3), S1) = some ((0, 4 * k + 4), S2) := by
      have := adv_down (x := 0) (y := 4 * k + 3) (d := 1) S1 (by omega)
        (fun _ => Or.inl (by rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega]; omega))
        (fun h => by omega)
        (Or.inl (by change label (1, 4 * k + 3) % 2 = label (0, 4 * k + 3) % 2; omega))
        (by rw [show 4 * k + 3 + 1 = 4 * k + 4 by omega]; omega)
        (by
          rw [show 4 * k + 3 + 1 = 4 * k + 4 by omega]
          simp only [S1, Finset.mem_insert, Prod.mk.injEq]
          push_neg
          exact ⟨fun _ => by omega, hcol _ (by omega)⟩)
      simpa [S2, show 4 * k + 3 + 1 = 4 * k + 4 by omega] using this
    have g3 : advance ((0, 4 * k + 4), S2) = some ((0, 4 * k + 2), S3) := by
      have := adv_up (x := 0) (y := 4 * k + 4) (d := 2) S2 (by omega) (by omega)
        (by rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]; omega)
        (by
          rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]
          simp only [S2, S1, Finset.mem_insert, Prod.mk.injEq]
          push_neg
          exact ⟨fun _ => by omega, fun _ => by omega, hcol _ (by omega)⟩)
      simpa [S3, show 4 * k + 4 - 2 = 4 * k + 2 by omega] using this
    have g4 : advance ((0, 4 * k + 2), S3) = some ((0, 4 * k + 1), S4) := by
      have := adv_up (x := 0) (y := 4 * k + 2) (d := 1) S3 (by omega) (by omega)
        (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega)
        (by
          rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]
          simp only [S3, S2, S1, Finset.mem_insert, Prod.mk.injEq]
          push_neg
          exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, hcol _ (by omega)⟩)
      simpa [S4, show 4 * k + 2 - 1 = 4 * k + 1 by omega] using this
    have h4 : steps ((0, 4 * (k + 1) + 1), S) 4 = some ((0, 4 * k + 1), S4) := by
      rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega]
      simp only [steps, Option.bind_some, g1, g2, g3, g4]
    have hcol4 : ∀ y, y < 4 * k + 1 → (0, y) ∉ S4 := by
      intro y hy
      simp only [S4, S3, S2, S1, Finset.mem_insert, Prod.mk.injEq]
      push_neg
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, hcol y (by omega)⟩
    have hlow4 : ∀ u v, v ≤ 1 → ((u, v) ∈ S4 ↔ (u, v) = (0, 4 * k + 1)) := by
      intro u v hv
      simp only [S4, S3, S2, S1, Finset.mem_insert, Prod.mk.injEq, hlow u v hv]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
          first | exact ⟨rfl, rfl⟩ | omega
      · rintro ⟨rfl, rfl⟩; left; exact ⟨rfl, rfl⟩
    obtain ⟨S', hS', hlow'⟩ := ih S4 hcol4 hlow4
    refine ⟨S', ?_, hlow'⟩
    have htot := steps_trans h4 hS'
    rwa [show 4 + 4 * k = 4 * (k + 1) by omega] at htot

lemma dead_from_01 (S : Finset Square)
    (hlow : ∀ u v : ℕ, v ≤ 1 → ((u, v) ∈ S ↔ (u, v) = (0, 1))) :
    ∃ k, steps ((0, 1), S) k = none := by
  apply diesCheck_sound (fun q => decide (q.2 ≤ 1)) 10 (0, 1) [(0, 1)] S
  · intro ⟨u, v⟩ hok
    have hv : v ≤ 1 := by simpa using hok
    simpa [List.mem_singleton] using hlow u v hv
  · decide

lemma case_col0 (y₀ : ℕ) (hy : 1 ≤ y₀) (S₀ : Finset Square) (hinv : InteriorInv (0, y₀) S₀) :
    ∃ k, steps ((0, y₀), S₀) k = none := by
  obtain ⟨k, r, hlt4, rfl⟩ : ∃ k r, r < 4 ∧ y₀ = 4 * k + 1 + r :=
    ⟨(y₀ - 1) / 4, (y₀ - 1) % 4, by omega, by omega⟩
  obtain ⟨hself, hrest⟩ := hinv
  have hcol0 : ∀ y, y ≠ 4 * k + 1 + r → (0, y) ∉ S₀ := by
    intro y hyne hmem
    rcases hrest (0, y) hmem with h1 | h2
    · simp at h1; exact hyne h1
    · omega
  have hlow0 : ∀ u v, v ≤ 1 → ((u, v) ∈ S₀ ↔ (u, v) = (0, 4 * k + 1 + r)) := by
    intro u v hv
    constructor
    · intro hmem
      rcases hrest (u, v) hmem with h1 | h2
      · exact h1
      · omega
    · intro h; rw [h]; exact hself
  have finish : ∀ m S1, steps ((0, 4 * k + 1 + r), S₀) m = some ((0, 4 * k + 1), S1) →
      (∀ y, y < 4 * k + 1 → (0, y) ∉ S1) →
      (∀ u v, v ≤ 1 → ((u, v) ∈ S1 ↔ (u, v) = (0, 4 * k + 1))) →
      ∃ n, steps ((0, 4 * k + 1 + r), S₀) n = none := by
    intro m S1 hm hc hl
    obtain ⟨S', hS', hlow'⟩ := col0_up_block k S1 hc hl
    obtain ⟨n, hn⟩ := dead_from_01 S' hlow'
    exact ⟨m + 4 * k + n, steps_none_trans (steps_trans hm hS') hn⟩
  have p1 : label (0, 4 * k + 1) % 2 = 1 := (label_4q_right 0 k 1).trans (by decide)
  have p2 : label (0, 4 * k + 2) % 2 = 0 := (label_4q_right 0 k 2).trans (by decide)
  have p3 : label (0, 4 * k + 3) % 2 = 0 := (label_4q_right 0 k 3).trans (by decide)
  have p4 : label (0, 4 * k + 4) % 2 = 1 := (label_4q_right 0 k 4).trans (by decide)
  have p13 : label (1, 4 * k + 3) % 2 = 0 := (label_4q_right 1 k 3).trans (by decide)
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with rfl | rfl | rfl | rfl
  · exact finish 0 S₀ rfl (fun y hy => hcol0 y (by omega)) hlow0
  · let S1 := insert (0, 4 * k + 1) S₀
    have g1 : advance ((0, 4 * k + 2), S₀) = some ((0, 4 * k + 1), S1) := by
      have := adv_up (x := 0) (y := 4 * k + 2) (d := 1) S₀ (by omega) (by omega)
        (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega)
        (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; exact hcol0 _ (by omega))
      simpa [S1, show 4 * k + 2 - 1 = 4 * k + 1 by omega] using this
    apply finish 1 S1 (by simp [steps, g1])
    · intro y hy; simp only [S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
      exact ⟨fun _ => by omega, hcol0 y (by omega)⟩
    · intro u v hv; simp only [S1, Finset.mem_insert, Prod.mk.injEq, hlow0 u v hv]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩) <;> first | exact ⟨rfl, rfl⟩ | omega
      · rintro ⟨rfl, rfl⟩; left; exact ⟨rfl, rfl⟩
  · let S1 := insert (0, 4 * k + 4) S₀
    let S2 := insert (0, 4 * k + 2) S1
    let S3 := insert (0, 4 * k + 1) S2
    have g1 : advance ((0, 4 * k + 3), S₀) = some ((0, 4 * k + 4), S1) := by
      have := adv_down (x := 0) (y := 4 * k + 3) (d := 1) S₀ (by omega)
        (fun _ => Or.inl (by rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega]; omega))
        (fun h => by omega)
        (Or.inl (by change label (1, 4 * k + 3) % 2 = label (0, 4 * k + 3) % 2; omega))
        (by rw [show 4 * k + 3 + 1 = 4 * k + 4 by omega]; omega)
        (by rw [show 4 * k + 3 + 1 = 4 * k + 4 by omega]; exact hcol0 _ (by omega))
      simpa [S1, show 4 * k + 3 + 1 = 4 * k + 4 by omega] using this
    have g2 : advance ((0, 4 * k + 4), S1) = some ((0, 4 * k + 2), S2) := by
      have := adv_up (x := 0) (y := 4 * k + 4) (d := 2) S1 (by omega) (by omega)
        (by rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]; omega)
        (by
          rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]
          simp only [S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, hcol0 _ (by omega)⟩)
      simpa [S2, show 4 * k + 4 - 2 = 4 * k + 2 by omega] using this
    have g3 : advance ((0, 4 * k + 2), S2) = some ((0, 4 * k + 1), S3) := by
      have := adv_up (x := 0) (y := 4 * k + 2) (d := 1) S2 (by omega) (by omega)
        (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega)
        (by
          rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]
          simp only [S2, S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, fun _ => by omega, hcol0 _ (by omega)⟩)
      simpa [S3, show 4 * k + 2 - 1 = 4 * k + 1 by omega] using this
    apply finish 3 S3 (by simp [steps, g1, g2, g3])
    · intro y hy; simp only [S3, S2, S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, hcol0 y (by omega)⟩
    · intro u v hv; simp only [S3, S2, S1, Finset.mem_insert, Prod.mk.injEq, hlow0 u v hv]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> first | exact ⟨rfl, rfl⟩ | omega
      · rintro ⟨rfl, rfl⟩; left; exact ⟨rfl, rfl⟩
  · let S1 := insert (0, 4 * k + 2) S₀
    let S2 := insert (0, 4 * k + 1) S1
    have g1 : advance ((0, 4 * k + 4), S₀) = some ((0, 4 * k + 2), S1) := by
      have := adv_up (x := 0) (y := 4 * k + 4) (d := 2) S₀ (by omega) (by omega)
        (by rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]; omega)
        (by rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]; exact hcol0 _ (by omega))
      simpa [S1, show 4 * k + 4 - 2 = 4 * k + 2 by omega] using this
    have g2 : advance ((0, 4 * k + 2), S1) = some ((0, 4 * k + 1), S2) := by
      have := adv_up (x := 0) (y := 4 * k + 2) (d := 1) S1 (by omega) (by omega)
        (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega)
        (by
          rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]
          simp only [S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, hcol0 _ (by omega)⟩)
      simpa [S2, show 4 * k + 2 - 1 = 4 * k + 1 by omega] using this
    apply finish 2 S2 (by simp [steps, g1, g2])
    · intro y hy; simp only [S2, S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
      exact ⟨fun _ => by omega, fun _ => by omega, hcol0 y (by omega)⟩
    · intro u v hv; simp only [S2, S1, Finset.mem_insert, Prod.mk.injEq, hlow0 u v hv]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> first | exact ⟨rfl, rfl⟩ | omega
      · rintro ⟨rfl, rfl⟩; left; exact ⟨rfl, rfl⟩

/-! ## Shared loops for Cases C and D -/

lemma row0_left_block : ∀ k : ℕ, ∀ S : Finset Square,
    (∀ x : ℕ, x < 4 * k + 2 → (x, 0) ∉ S) →
    ∃ S' : Finset Square,
      steps ((4 * k + 3, 0), S) (4 * k) = some ((3, 0), S') ∧
      (∀ x : ℕ, (x, 0) ∈ S' ↔ (x, 0) ∈ S ∨ (2 ≤ x ∧ x < 4 * k + 2)) ∧
      (∀ q : Square, q.2 ≠ 0 → (q ∈ S' ↔ q ∈ S)) := by
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨S, rfl, fun x => ⟨Or.inl, fun h => h.elim id (fun h => by omega)⟩, fun _ _ => Iff.rfl⟩
  | succ k ih =>
    intro S h0
    have p1 : label (4 * k + 1, 0) % 2 = 0 := (label_4q_left k 1 0).trans (by decide)
    have p2 : label (4 * k + 2, 0) % 2 = 0 := (label_4q_left k 2 0).trans (by decide)
    have p3 : label (4 * k + 3, 0) % 2 = 1 := (label_4q_left k 3 0).trans (by decide)
    have p4 : label (4 * k + 4, 0) % 2 = 1 := (label_4q_left k 4 0).trans (by decide)
    have p5 : label (4 * k + 5, 0) % 2 = 0 := (label_4q_left k 5 0).trans (by decide)
    have p7 : label (4 * k + 7, 0) % 2 = 1 := (label_4q_left k 7 0).trans (by decide)
    let S1 := insert (4 * k + 5, 0) S
    let S2 := insert (4 * k + 4, 0) S1
    let S3 := insert (4 * k + 2, 0) S2
    let S4 := insert (4 * k + 3, 0) S3
    have g1 : advance ((4 * k + 7, 0), S) = some ((4 * k + 5, 0), S1) := by
      have := adv_left (x := 4 * k + 7) (y := 0) (d := 2) S (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 7 - 2 = 4 * k + 5 by omega]; omega)
        (by rw [show 4 * k + 7 - 2 = 4 * k + 5 by omega]; exact h0 _ (by omega))
      simpa [S1, show 4 * k + 7 - 2 = 4 * k + 5 by omega] using this
    have g2 : advance ((4 * k + 5, 0), S1) = some ((4 * k + 4, 0), S2) := by
      have := adv_left (x := 4 * k + 5) (y := 0) (d := 1) S1 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 5 - 1 = 4 * k + 4 by omega]; omega)
        (by
          rw [show 4 * k + 5 - 1 = 4 * k + 4 by omega]
          simp only [S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, h0 _ (by omega)⟩)
      simpa [S2, show 4 * k + 5 - 1 = 4 * k + 4 by omega] using this
    have g3 : advance ((4 * k + 4, 0), S2) = some ((4 * k + 2, 0), S3) := by
      have := adv_left (x := 4 * k + 4) (y := 0) (d := 2) S2 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]; omega)
        (by
          rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]
          simp only [S2, S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, fun _ => by omega, h0 _ (by omega)⟩)
      simpa [S3, show 4 * k + 4 - 2 = 4 * k + 2 by omega] using this
    have g4 : advance ((4 * k + 2, 0), S3) = some ((4 * k + 3, 0), S4) := by
      have := adv_right (x := 4 * k + 2) (y := 0) (d := 1) S3 (by omega) (fun h => by omega)
        (fun _ => Or.inl (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega))
        (by rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]; omega)
        (by
          rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]
          simp only [S3, S2, S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, h0 _ (by omega)⟩)
      simpa [S4, show 4 * k + 2 + 1 = 4 * k + 3 by omega] using this
    have h4 : steps ((4 * (k + 1) + 3, 0), S) 4 = some ((4 * k + 3, 0), S4) := by
      rw [show 4 * (k + 1) + 3 = 4 * k + 7 by omega]
      simp only [steps, Option.bind_some, g1, g2, g3, g4]
    have h0' : ∀ x, x < 4 * k + 2 → (x, 0) ∉ S4 := by
      intro x hx
      simp only [S4, S3, S2, S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, h0 x (by omega)⟩
    obtain ⟨S', hS', hr0, hother⟩ := ih S4 h0'
    refine ⟨S', ?_, ?_, ?_⟩
    · have htot := steps_trans h4 hS'
      rwa [show 4 + 4 * k = 4 * (k + 1) by omega] at htot
    · intro x
      by_cases hS : (x, 0) ∈ S <;>
        simp [hr0 x, S4, S3, S2, S1, hS] <;> omega
    · intro q hq
      rw [hother q hq]
      simp only [S4, S3, S2, S1, Finset.mem_insert]
      have hne : ∀ a : ℕ, q ≠ (a, 0) := fun a h => hq (by rw [h])
      simp [hne]

lemma row0_finish_and_turn (S : Finset Square)
    (h00 : (0, 0) ∉ S) (h10 : (1, 0) ∉ S) (h20 : (2, 0) ∈ S)
    (h02 : (0, 2) ∉ S) (h1 : ∀ x ≤ 3, (x, 1) ∉ S) :
    ∃ S' : Finset Square,
      steps ((3, 0), S) 7 = some ((3, 1), S') ∧
      (∀ x : ℕ, (x, 0) ∈ S' ↔ (x, 0) ∈ S ∨ x ≤ 1) ∧
      (∀ x : ℕ, (x, 1) ∈ S' ↔ (x, 1) ∈ S ∨ x ≤ 3) ∧
      (∀ x : ℕ, (x, 2) ∈ S' ↔ (x, 2) ∈ S ∨ x = 0) ∧
      (∀ q : Square, 3 ≤ q.2 → (q ∈ S' ↔ q ∈ S)) := by
  let S1 := insert (1, 0) S
  let S2 := insert (0, 0) S1
  let S3 := insert (0, 2) S2
  let S4 := insert (0, 1) S3
  let S5 := insert (2, 1) S4
  let S6 := insert (1, 1) S5
  let S7 := insert (3, 1) S6
  have g1 : advance ((3, 0), S) = some ((1, 0), S1) := by
    simpa [S1] using adv_left (x := 3) (y := 0) (d := 2) S (by decide) (fun h => by omega) (by omega)
      (by decide) h10
  have g2 : advance ((1, 0), S1) = some ((0, 0), S2) := by
    simpa [S2] using adv_left (x := 1) (y := 0) (d := 1) S1 (by decide) (fun h => by omega) (by omega)
      (by decide) (by simp [S1, h00])
  have g3 : advance ((0, 0), S2) = some ((0, 2), S3) := by
    simpa [S3] using adv_down (x := 0) (y := 0) (d := 2) S2 (by decide) (fun h => by omega) (fun h => by omega)
      (Or.inr (by simp [S2, S1, h20])) (by decide) (by simp [S2, S1, h02])
  have g4 : advance ((0, 2), S3) = some ((0, 1), S4) := by
    simpa [S4] using adv_up (x := 0) (y := 2) (d := 1) S3 (by decide) (by omega)
      (by decide) (by simp [S3, S2, S1, h1 0 (by omega)])
  have g5 : advance ((0, 1), S4) = some ((2, 1), S5) := by
    simpa [S5] using adv_right (x := 0) (y := 1) (d := 2) S4 (by decide) (fun h => by omega) (fun h => by omega)
      (by decide) (by simp [S4, S3, S2, S1, h1 2 (by omega)])
  have g6 : advance ((2, 1), S5) = some ((1, 1), S6) := by
    simpa [S6] using adv_left (x := 2) (y := 1) (d := 1) S5 (by decide) (fun _ => Or.inl (by decide)) (by omega)
      (by decide) (by simp [S5, S4, S3, S2, S1, h1 1 (by omega)])
  have g7 : advance ((1, 1), S6) = some ((3, 1), S7) := by
    simpa [S7] using adv_right (x := 1) (y := 1) (d := 2) S6 (by decide) (fun h => by omega) (fun h => by omega)
      (by decide) (by simp [S6, S5, S4, S3, S2, S1, h1 3 (by omega)])
  refine ⟨S7, by simp [steps, g1, g2, g3, g4, g5, g6, g7], ?_, ?_, ?_, ?_⟩
  · intro x; by_cases hS : (x, 0) ∈ S <;> simp [S7, S6, S5, S4, S3, S2, S1, hS] <;> omega
  · intro x; by_cases hS : (x, 1) ∈ S <;> simp [S7, S6, S5, S4, S3, S2, S1, hS] <;> omega
  · intro x; by_cases hS : (x, 2) ∈ S <;> simp [S7, S6, S5, S4, S3, S2, S1, hS] <;> omega
  · intro q hq
    simp only [S7, S6, S5, S4, S3, S2, S1, Finset.mem_insert]
    have hne : ∀ a b, b ≤ 2 → q ≠ (a, b) := fun a b hb h => by rw [h] at hq; omega
    simp [hne 3 1 (by omega), hne 1 1 (by omega), hne 2 1 (by omega), hne 0 1 (by omega),
      hne 0 2 (by omega), hne 0 0 (by omega), hne 1 0 (by omega)]

lemma row1_right_block : ∀ m : ℕ, ∀ S : Finset Square,
    (∀ j : ℕ, j < m → (4 * j + 3, 0) ∈ S) →
    (∀ x : ℕ, x < 4 → (x, 1) ∈ S) →
    (∀ x : ℕ, 4 ≤ x → x < 4 * m + 4 → (x, 1) ∉ S) →
    ∃ S' : Finset Square,
      steps ((3, 1), S) (4 * m) = some ((4 * m + 3, 1), S') ∧
      (∀ x : ℕ, (x, 1) ∈ S' ↔ (x, 1) ∈ S ∨ x < 4 * m + 4) ∧
      (∀ q : Square, q.2 ≠ 1 → (q ∈ S' ↔ q ∈ S)) := by
  intro m
  induction m with
  | zero =>
    intro S _ hlo _
    refine ⟨S, rfl, fun x => ?_, fun _ _ => Iff.rfl⟩
    exact ⟨Or.inl, fun h => h.elim id (hlo x)⟩
  | succ m ih =>
    intro S h0 hlo hhi
    obtain ⟨S1, hS1, hr1, hother⟩ :=
      ih S (fun j hj => h0 j (by omega)) hlo (fun x h4 hx => hhi x h4 (by omega))
    have p2 : label (4 * m + 2, 1) % 2 = 0 := (label_4q_left m 2 1).trans (by decide)
    have p3 : label (4 * m + 3, 1) % 2 = 0 := (label_4q_left m 3 1).trans (by decide)
    have p4 : label (4 * m + 4, 1) % 2 = 1 := (label_4q_left m 4 1).trans (by decide)
    have p5 : label (4 * m + 5, 1) % 2 = 1 := (label_4q_left m 5 1).trans (by decide)
    have p6 : label (4 * m + 6, 1) % 2 = 0 := (label_4q_left m 6 1).trans (by decide)
    have p7 : label (4 * m + 7, 1) % 2 = 0 := (label_4q_left m 7 1).trans (by decide)
    have p60 : label (4 * m + 6, 0) % 2 = 0 := (label_4q_left m 6 0).trans (by decide)
    let Sa := insert (4 * m + 4, 1) S1
    let Sb := insert (4 * m + 6, 1) Sa
    let Sc := insert (4 * m + 5, 1) Sb
    let Sd := insert (4 * m + 7, 1) Sc
    have h4m30 : (4 * m + 3, 0) ∈ S1 := (hother (4 * m + 3, 0) (by simp)).mpr (h0 m (by omega))
    have hnot : ∀ x, 4 * m + 4 ≤ x → x < 4 * m + 8 → (x, 1) ∉ S1 := by
      intro x hx1 hx2 hmem
      rcases (hr1 x).mp hmem with hs | hlt
      · exact hhi x (by omega) (by omega) hs
      · omega
    have g1 : advance ((4 * m + 3, 1), S1) = some ((4 * m + 4, 1), Sa) := by
      have := adv_right (x := 4 * m + 3) (y := 1) (d := 1) S1 (by omega)
        (fun _ => Or.inr h4m30)
        (fun _ => Or.inl (by rw [show 4 * m + 3 - 1 = 4 * m + 2 by omega]; omega))
        (by rw [show 4 * m + 3 + 1 = 4 * m + 4 by omega]; omega)
        (by rw [show 4 * m + 3 + 1 = 4 * m + 4 by omega]; exact hnot _ (by omega) (by omega))
      simpa [Sa, show 4 * m + 3 + 1 = 4 * m + 4 by omega] using this
    have g2 : advance ((4 * m + 4, 1), Sa) = some ((4 * m + 6, 1), Sb) := by
      have := adv_right (x := 4 * m + 4) (y := 1) (d := 2) Sa (by omega)
        (fun h => by omega)
        (fun _ => Or.inr (Finset.mem_insert_of_mem ((hr1 _).mpr (Or.inr (by omega)))))
        (by rw [show 4 * m + 4 + 2 = 4 * m + 6 by omega]; omega)
        (by
          rw [show 4 * m + 4 + 2 = 4 * m + 6 by omega]
          simp only [Sa, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, hnot _ (by omega) (by omega)⟩)
      simpa [Sb, show 4 * m + 4 + 2 = 4 * m + 6 by omega] using this
    have g3 : advance ((4 * m + 6, 1), Sb) = some ((4 * m + 5, 1), Sc) := by
      have := adv_left (x := 4 * m + 6) (y := 1) (d := 1) Sb (by omega)
        (fun _ => Or.inl (by change label (4 * m + 6, 0) % 2 = label (4 * m + 6, 1) % 2; omega)) (by omega)
        (by rw [show 4 * m + 6 - 1 = 4 * m + 5 by omega]; omega)
        (by
          rw [show 4 * m + 6 - 1 = 4 * m + 5 by omega]
          simp only [Sb, Sa, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, fun _ => by omega, hnot _ (by omega) (by omega)⟩)
      simpa [Sc, show 4 * m + 6 - 1 = 4 * m + 5 by omega] using this
    have g4 : advance ((4 * m + 5, 1), Sc) = some ((4 * m + 7, 1), Sd) := by
      have := adv_right (x := 4 * m + 5) (y := 1) (d := 2) Sc (by omega)
        (fun h => by omega)
        (fun _ => Or.inr (by
          simp only [Sc, Sb, Sa, Finset.mem_insert]
          right; right; right
          exact (hr1 _).mpr (Or.inr (by omega))))
        (by rw [show 4 * m + 5 + 2 = 4 * m + 7 by omega]; omega)
        (by
          rw [show 4 * m + 5 + 2 = 4 * m + 7 by omega]
          simp only [Sc, Sb, Sa, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, hnot _ (by omega) (by omega)⟩)
      simpa [Sd, show 4 * m + 5 + 2 = 4 * m + 7 by omega] using this
    refine ⟨Sd, ?_, ?_, ?_⟩
    · rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by omega]
      simp only [steps, hS1, Option.bind_some, g1, g2, g3, g4]
    · intro x
      by_cases hS : (x, 1) ∈ S <;>
        simp [Sd, Sc, Sb, Sa, hr1 x, hS] <;> omega
    · intro q hq
      simp only [Sd, Sc, Sb, Sa, Finset.mem_insert]
      have hne : ∀ a : ℕ, q ≠ (a, 1) := fun a h => hq (by rw [h])
      simp [hne, hother q hq]

/-! ## Case C: Row `y = 0` (`x₀ ≥ 2`) terminates -/

lemma small_boundary_dead (x₀ y₀ : ℕ) (S₀ : Finset Square)
    (hinv : InteriorInv (x₀, y₀) S₀) (fuel : ℕ)
    (hchk : diesCheck (fun q => decide (q.2 < 2 ∨ q.1 < x₀)) fuel (x₀, y₀) [(x₀, y₀)] = true) :
    ∃ k, steps ((x₀, y₀), S₀) k = none := by
  obtain ⟨hself, hrest⟩ := hinv
  apply diesCheck_sound (fun q => decide (q.2 < 2 ∨ q.1 < x₀)) fuel (x₀, y₀) [(x₀, y₀)] S₀
  · intro q hok
    have hq : q.2 < 2 ∨ q.1 < x₀ := by simpa using hok
    simp only [List.mem_singleton]
    constructor
    · intro hmem
      rcases hrest q hmem with rfl | h2
      · rfl
      · omega
    · intro h; rw [h]; exact hself
  · exact hchk

lemma case_row0 (x₀ : ℕ) (hx : 2 ≤ x₀) (S₀ : Finset Square) (hinv : InteriorInv (x₀, 0) S₀) :
    ∃ k, steps ((x₀, 0), S₀) k = none := by
  by_cases h2 : x₀ = 2
  · subst h2; exact small_boundary_dead 2 0 S₀ hinv 20 (by decide)
  by_cases h3 : x₀ = 3
  · subst h3; exact small_boundary_dead 3 0 S₀ hinv 10 (by decide)
  have hx4 : 4 ≤ x₀ := by omega
  obtain ⟨hself, hrest⟩ := hinv
  have hr0_init : ∀ x, (x, 0) ∈ S₀ ↔ x = x₀ := by
    intro x
    constructor
    · intro hmem
      rcases hrest (x, 0) hmem with h1 | h2
      · simpa using h1
      · omega
    · intro h; rw [h]; exact hself
  have hr1_init : ∀ x, (x, 1) ∉ S₀ := by
    intro x hmem
    rcases hrest (x, 1) hmem with h1 | h2
    · simp at h1
    · omega
  have h02_init : (0, 2) ∉ S₀ := by
    intro hmem
    rcases hrest (0, 2) hmem with h1 | h2
    · simp at h1
    · omega
  -- Helper: from (4k+3, 0) with (2,0) visited (either k ≥ 1 or already in S), reach (4k+7, 1)
  have march_to_top : ∀ (k : ℕ) (S : Finset Square),
      (∀ x, x < 4 * k + 2 → (x, 0) ∉ S) →
      (k = 0 → (2, 0) ∈ S) →
      ((4 * k + 3, 0) ∈ S) →
      (∀ x, (x, 1) ∉ S) →
      (0, 2) ∉ S →
      ∃ S' : Finset Square,
        steps ((4 * k + 3, 0), S) (4 * k + 7 + 4 * (k + 1)) = some ((4 * (k + 1) + 3, 1), S') ∧
        (∀ x, (x, 0) ∈ S' ↔ (x, 0) ∈ S ∨ x < 4 * k + 2) ∧
        (∀ x, (x, 1) ∈ S' ↔ x < 4 * (k + 1) + 4) := by
    intro k S hlt hk0 h4k3 hr1 h02
    obtain ⟨S1, hS1, h1r0, h1oth⟩ := row0_left_block k S hlt
    have h20 : (2, 0) ∈ S1 := by
      rw [h1r0 2]
      by_cases hk : k = 0
      · exact Or.inl (hk0 hk)
      · exact Or.inr (by omega)
    obtain ⟨S2, hS2, h2r0, h2r1, _, _⟩ := row0_finish_and_turn S1
      (by rw [h1r0 0]; push_neg; exact ⟨hlt 0 (by omega), by omega⟩)
      (by rw [h1r0 1]; push_neg; exact ⟨hlt 1 (by omega), by omega⟩)
      h20
      (by rw [h1oth (0, 2) (by decide)]; exact h02)
      (fun x _ => by rw [h1oth (x, 1) (by simp)]; exact hr1 x)
    have h2r0' : ∀ x, (x, 0) ∈ S2 ↔ (x, 0) ∈ S ∨ x < 4 * k + 2 := by
      intro x; by_cases hS : (x, 0) ∈ S <;> simp [h2r0 x, h1r0 x, hS] <;> omega
    have h2r1' : ∀ x, (x, 1) ∈ S2 ↔ x ≤ 3 := by
      intro x; rw [h2r1 x, h1oth (x, 1) (by simp)]
      simp [hr1 x]
    obtain ⟨S3, hS3, h3r1, h3oth⟩ := row1_right_block (k + 1) S2
      (fun j hj => by
        rw [h2r0' (4 * j + 3)]
        by_cases hjk : j = k
        · subst hjk; exact Or.inl h4k3
        · exact Or.inr (by omega))
      (fun x hx => (h2r1' x).mpr (by omega))
      (fun x h4 _ => by rw [h2r1' x]; omega)
    refine ⟨S3, steps_trans (steps_trans hS1 hS2) hS3, ?_, ?_⟩
    · intro x; rw [h3oth (x, 0) (by simp), h2r0' x]
    · intro x; rw [h3r1 x, h2r1' x]; omega
  -- Split x₀ ≥ 4 into 4 residues: 4k+4 (k≥0), 4k+5 (k≥0), 4k+2 (k≥1), 4k+3 (k≥1)
  have hmod : x₀ % 4 = 0 ∨ x₀ % 4 = 1 ∨ x₀ % 4 = 2 ∨ x₀ % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · -- x₀ = 4k + 4 (k ≥ 0)
    obtain ⟨k, rfl⟩ : ∃ k, x₀ = 4 * k + 4 := ⟨x₀ / 4 - 1, by omega⟩
    have p2 : label (4 * k + 2, 0) % 2 = 0 := (label_4q_left k 2 0).trans (by decide)
    have p1 : label (4 * k + 1, 0) % 2 = 0 := (label_4q_left k 1 0).trans (by decide)
    have p3 : label (4 * k + 3, 0) % 2 = 1 := (label_4q_left k 3 0).trans (by decide)
    have p4 : label (4 * k + 4, 0) % 2 = 1 := (label_4q_left k 4 0).trans (by decide)
    let Sa := insert (4 * k + 2, 0) S₀
    let Sb := insert (4 * k + 3, 0) Sa
    have e1 : advance ((4 * k + 4, 0), S₀) = some ((4 * k + 2, 0), Sa) := by
      have := adv_left (x := 4 * k + 4) (y := 0) (d := 2) S₀ (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]; omega)
        (by rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega, hr0_init]; omega)
      simpa [Sa, show 4 * k + 4 - 2 = 4 * k + 2 by omega] using this
    have e2 : advance ((4 * k + 2, 0), Sa) = some ((4 * k + 3, 0), Sb) := by
      have := adv_right (x := 4 * k + 2) (y := 0) (d := 1) Sa (by omega) (fun h => by omega)
        (fun _ => Or.inl (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega))
        (by rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]; omega)
        (by
          rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]
          simp only [Sa, Finset.mem_insert, Prod.mk.injEq, hr0_init]; omega)
      simpa [Sb, show 4 * k + 2 + 1 = 4 * k + 3 by omega] using this
    obtain ⟨S', hS', hr0', hr1'⟩ := march_to_top k Sb
      (fun x hx => by simp only [Sb, Sa, Finset.mem_insert, Prod.mk.injEq, hr0_init]; omega)
      (fun hk => by subst hk; simp [Sb, Sa])
      (by simp [Sb])
      (fun x => by simp [Sb, Sa, hr1_init x])
      (by simp [Sb, Sa, h02_init])
    have hr0'' : ∀ x, (x, 0) ∈ S' ↔ x ≤ 4 * k + 4 := by
      intro x; rw [hr0' x]; simp only [Sb, Sa, Finset.mem_insert, Prod.mk.injEq, and_true, hr0_init]; omega
    -- At (4m+3, 1) with m = k + 1: step UP to (4m+3, 0), LEFT to (4m+1, 0), DEAD!
    set m := k + 1
    have pm31 : label (4 * m + 3, 1) % 2 = 0 := (label_4q_left m 3 1).trans (by decide)
    have pm30 : label (4 * m + 3, 0) % 2 = 1 := (label_4q_left m 3 0).trans (by decide)
    have pm10 : label (4 * m + 1, 0) % 2 = 0 := (label_4q_left m 1 0).trans (by decide)
    have pm20 : label (4 * m + 2, 0) % 2 = 0 := (label_4q_left m 2 0).trans (by decide)
    let T1 := insert (4 * m + 3, 0) S'
    let T2 := insert (4 * m + 1, 0) T1
    have d1 : advance ((4 * m + 3, 1), S') = some ((4 * m + 3, 0), T1) := by
      simpa [T1] using adv_up (x := 4 * m + 3) (y := 1) (d := 1) S' (by omega) (by omega)
        (by change label (4 * m + 3, 0) % 2 ≠ label (4 * m + 3, 1) % 2; omega)
        (by change (4 * m + 3, 0) ∉ S'; rw [hr0'']; omega)
    have d2 : advance ((4 * m + 3, 0), T1) = some ((4 * m + 1, 0), T2) := by
      have := adv_left (x := 4 * m + 3) (y := 0) (d := 2) T1 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * m + 3 - 2 = 4 * m + 1 by omega]; omega)
        (by
          rw [show 4 * m + 3 - 2 = 4 * m + 1 by omega]
          simp only [T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T2, show 4 * m + 3 - 2 = 4 * m + 1 by omega] using this
    have d3 : advance ((4 * m + 1, 0), T2) = none := by
      apply adv_none (d := 1) T2 (by omega) (fun h => by omega)
      · intro _; right
        rw [show 4 * m + 1 - 1 = 4 * m by omega]
        simp only [T2, T1, Finset.mem_insert, hr0'']; right; right; omega
      · left; rw [show 4 * m + 1 + 1 = 4 * m + 2 by omega]; omega
      · right; simp only [T2, T1, Finset.mem_insert, hr1']; right; right; omega
    refine ⟨2 + (4 * k + 7 + 4 * m) + 3, ?_⟩
    exact steps_none_trans (steps_trans (by simp [steps, e1, e2] : steps ((4 * k + 4, 0), S₀) 2 = some ((4 * k + 3, 0), Sb)) hS')
      (by simp [steps, d1, d2, d3])
  · -- x₀ = 4k + 5 (k ≥ 0)
    obtain ⟨k, rfl⟩ : ∃ k, x₀ = 4 * k + 5 := ⟨x₀ / 4 - 1, by omega⟩
    have p1 : label (4 * k + 1, 0) % 2 = 0 := (label_4q_left k 1 0).trans (by decide)
    have p2 : label (4 * k + 2, 0) % 2 = 0 := (label_4q_left k 2 0).trans (by decide)
    have p3 : label (4 * k + 3, 0) % 2 = 1 := (label_4q_left k 3 0).trans (by decide)
    have p4 : label (4 * k + 4, 0) % 2 = 1 := (label_4q_left k 4 0).trans (by decide)
    have p5 : label (4 * k + 5, 0) % 2 = 0 := (label_4q_left k 5 0).trans (by decide)
    let Sa := insert (4 * k + 4, 0) S₀
    let Sb := insert (4 * k + 2, 0) Sa
    let Sc := insert (4 * k + 3, 0) Sb
    have e1 : advance ((4 * k + 5, 0), S₀) = some ((4 * k + 4, 0), Sa) := by
      have := adv_left (x := 4 * k + 5) (y := 0) (d := 1) S₀ (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 5 - 1 = 4 * k + 4 by omega]; omega)
        (by rw [show 4 * k + 5 - 1 = 4 * k + 4 by omega, hr0_init]; omega)
      simpa [Sa, show 4 * k + 5 - 1 = 4 * k + 4 by omega] using this
    have e2 : advance ((4 * k + 4, 0), Sa) = some ((4 * k + 2, 0), Sb) := by
      have := adv_left (x := 4 * k + 4) (y := 0) (d := 2) Sa (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]; omega)
        (by
          rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega]
          simp only [Sa, Finset.mem_insert, Prod.mk.injEq, hr0_init]; omega)
      simpa [Sb, show 4 * k + 4 - 2 = 4 * k + 2 by omega] using this
    have e3 : advance ((4 * k + 2, 0), Sb) = some ((4 * k + 3, 0), Sc) := by
      have := adv_right (x := 4 * k + 2) (y := 0) (d := 1) Sb (by omega) (fun h => by omega)
        (fun _ => Or.inl (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega))
        (by rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]; omega)
        (by
          rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]
          simp only [Sb, Sa, Finset.mem_insert, Prod.mk.injEq, hr0_init]; omega)
      simpa [Sc, show 4 * k + 2 + 1 = 4 * k + 3 by omega] using this
    obtain ⟨S', hS', hr0', hr1'⟩ := march_to_top k Sc
      (fun x hx => by simp only [Sc, Sb, Sa, Finset.mem_insert, Prod.mk.injEq, hr0_init]; omega)
      (fun hk => by subst hk; simp [Sc, Sb])
      (by simp [Sc])
      (fun x => by simp [Sc, Sb, Sa, hr1_init x])
      (by simp [Sc, Sb, Sa, h02_init])
    have hr0'' : ∀ x, (x, 0) ∈ S' ↔ x ≤ 4 * k + 5 := by
      intro x; rw [hr0' x]; simp only [Sc, Sb, Sa, Finset.mem_insert, Prod.mk.injEq, and_true, hr0_init]; omega
    set m := k + 1
    have pm31 : label (4 * m + 3, 1) % 2 = 0 := (label_4q_left m 3 1).trans (by decide)
    have pm30 : label (4 * m + 3, 0) % 2 = 1 := (label_4q_left m 3 0).trans (by decide)
    have pm50 : label (4 * m + 5, 0) % 2 = 0 := (label_4q_left m 5 0).trans (by decide)
    have pm40 : label (4 * m + 4, 0) % 2 = 1 := (label_4q_left m 4 0).trans (by decide)
    have pm20 : label (4 * m + 2, 0) % 2 = 0 := (label_4q_left m 2 0).trans (by decide)
    have pm10 : label (4 * m + 1, 0) % 2 = 0 := (label_4q_left m 1 0).trans (by decide)
    have pm21 : label (4 * m + 2, 1) % 2 = 0 := (label_4q_left m 2 1).trans (by decide)
    let T1 := insert (4 * m + 3, 0) S'
    let T2 := insert (4 * m + 5, 0) T1
    let T3 := insert (4 * m + 4, 0) T2
    let T4 := insert (4 * m + 2, 0) T3
    have d1 : advance ((4 * m + 3, 1), S') = some ((4 * m + 3, 0), T1) := by
      simpa [T1] using adv_up (x := 4 * m + 3) (y := 1) (d := 1) S' (by omega) (by omega)
        (by change label (4 * m + 3, 0) % 2 ≠ label (4 * m + 3, 1) % 2; omega)
        (by change (4 * m + 3, 0) ∉ S'; rw [hr0'']; omega)
    have d2 : advance ((4 * m + 3, 0), T1) = some ((4 * m + 5, 0), T2) := by
      have := adv_right (x := 4 * m + 3) (y := 0) (d := 2) T1 (by omega) (fun h => by omega)
        (fun _ => Or.inr (Finset.mem_insert_of_mem ((hr0'' _).mpr (by omega))))
        (by rw [show 4 * m + 3 + 2 = 4 * m + 5 by omega]; omega)
        (by
          rw [show 4 * m + 3 + 2 = 4 * m + 5 by omega]
          simp only [T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T2, show 4 * m + 3 + 2 = 4 * m + 5 by omega] using this
    have d3 : advance ((4 * m + 5, 0), T2) = some ((4 * m + 4, 0), T3) := by
      have := adv_left (x := 4 * m + 5) (y := 0) (d := 1) T2 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * m + 5 - 1 = 4 * m + 4 by omega]; omega)
        (by
          rw [show 4 * m + 5 - 1 = 4 * m + 4 by omega]
          simp only [T2, T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T3, show 4 * m + 5 - 1 = 4 * m + 4 by omega] using this
    have d4 : advance ((4 * m + 4, 0), T3) = some ((4 * m + 2, 0), T4) := by
      have := adv_left (x := 4 * m + 4) (y := 0) (d := 2) T3 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * m + 4 - 2 = 4 * m + 2 by omega]; omega)
        (by
          rw [show 4 * m + 4 - 2 = 4 * m + 2 by omega]
          simp only [T3, T2, T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T4, show 4 * m + 4 - 2 = 4 * m + 2 by omega] using this
    have d5 : advance ((4 * m + 2, 0), T4) = none := by
      apply adv_none (d := 1) T4 (by omega) (fun h => by omega)
      · intro _; left; rw [show 4 * m + 2 - 1 = 4 * m + 1 by omega]; omega
      · right; rw [show 4 * m + 2 + 1 = 4 * m + 3 by omega]; simp [T4, T3, T2, T1]
      · left; change label (4 * m + 2, 1) % 2 = label (4 * m + 2, 0) % 2; omega
    refine ⟨3 + (4 * k + 7 + 4 * m) + 5, ?_⟩
    exact steps_none_trans
      (steps_trans (by simp [steps, e1, e2, e3] : steps ((4 * k + 5, 0), S₀) 3 = some ((4 * k + 3, 0), Sc)) hS')
      (by simp [steps, d1, d2, d3, d4, d5])
  · -- x₀ = 4k + 2 (k ≥ 1)
    obtain ⟨k, hk1, rfl⟩ : ∃ k, 1 ≤ k ∧ x₀ = 4 * k + 2 := ⟨x₀ / 4, by omega, by omega⟩
    have p1 : label (4 * k + 1, 0) % 2 = 0 := (label_4q_left k 1 0).trans (by decide)
    have p2 : label (4 * k + 2, 0) % 2 = 0 := (label_4q_left k 2 0).trans (by decide)
    have p3 : label (4 * k + 3, 0) % 2 = 1 := (label_4q_left k 3 0).trans (by decide)
    let Sa := insert (4 * k + 3, 0) S₀
    have e1 : advance ((4 * k + 2, 0), S₀) = some ((4 * k + 3, 0), Sa) := by
      have := adv_right (x := 4 * k + 2) (y := 0) (d := 1) S₀ (by omega) (fun h => by omega)
        (fun _ => Or.inl (by rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega))
        (by rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]; omega)
        (by rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega, hr0_init]; omega)
      simpa [Sa, show 4 * k + 2 + 1 = 4 * k + 3 by omega] using this
    obtain ⟨S', hS', hr0', _⟩ := march_to_top k Sa
      (fun x hx => by simp only [Sa, Finset.mem_insert, Prod.mk.injEq, hr0_init]; omega)
      (fun hk => by omega)
      (by simp [Sa])
      (fun x => by simp [Sa, hr1_init x])
      (by simp [Sa, h02_init])
    have hr0'' : ∀ x, (x, 0) ∈ S' ↔ x ≤ 4 * k + 3 := by
      intro x; rw [hr0' x]; simp only [Sa, Finset.mem_insert, Prod.mk.injEq, and_true, hr0_init]; omega
    set m := k + 1
    have pm31 : label (4 * m + 3, 1) % 2 = 0 := (label_4q_left m 3 1).trans (by decide)
    have pm30 : label (4 * m + 3, 0) % 2 = 1 := (label_4q_left m 3 0).trans (by decide)
    have pm10 : label (4 * m + 1, 0) % 2 = 0 := (label_4q_left m 1 0).trans (by decide)
    have pm00 : label (4 * m, 0) % 2 = 1 := (label_4q_left m 0 0).trans (by decide)
    have pm20 : label (4 * m + 2, 0) % 2 = 0 := (label_4q_left m 2 0).trans (by decide)
    have pm21 : label (4 * m + 2, 1) % 2 = 0 := (label_4q_left m 2 1).trans (by decide)
    let T1 := insert (4 * m + 3, 0) S'
    let T2 := insert (4 * m + 1, 0) T1
    let T3 := insert (4 * m, 0) T2
    let T4 := insert (4 * m + 2, 0) T3
    have d1 : advance ((4 * m + 3, 1), S') = some ((4 * m + 3, 0), T1) := by
      simpa [T1] using adv_up (x := 4 * m + 3) (y := 1) (d := 1) S' (by omega) (by omega)
        (by change label (4 * m + 3, 0) % 2 ≠ label (4 * m + 3, 1) % 2; omega)
        (by change (4 * m + 3, 0) ∉ S'; rw [hr0'']; omega)
    have d2 : advance ((4 * m + 3, 0), T1) = some ((4 * m + 1, 0), T2) := by
      have := adv_left (x := 4 * m + 3) (y := 0) (d := 2) T1 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * m + 3 - 2 = 4 * m + 1 by omega]; omega)
        (by
          rw [show 4 * m + 3 - 2 = 4 * m + 1 by omega]
          simp only [T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T2, show 4 * m + 3 - 2 = 4 * m + 1 by omega] using this
    have d3 : advance ((4 * m + 1, 0), T2) = some ((4 * m, 0), T3) := by
      have := adv_left (x := 4 * m + 1) (y := 0) (d := 1) T2 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * m + 1 - 1 = 4 * m by omega]; omega)
        (by
          rw [show 4 * m + 1 - 1 = 4 * m by omega]
          simp only [T2, T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T3, show 4 * m + 1 - 1 = 4 * m by omega] using this
    have d4 : advance ((4 * m, 0), T3) = some ((4 * m + 2, 0), T4) := by
      have := adv_right (x := 4 * m) (y := 0) (d := 2) T3 (by omega) (fun h => by omega)
        (fun _ => Or.inr (by
          simp only [T3, T2, T1, Finset.mem_insert, hr0'']; right; right; right; omega))
        (by omega)
        (by simp only [T3, T2, T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T4] using this
    have d5 : advance ((4 * m + 2, 0), T4) = none := by
      apply adv_none (d := 1) T4 (by omega) (fun h => by omega)
      · intro _; left; rw [show 4 * m + 2 - 1 = 4 * m + 1 by omega]; omega
      · right; rw [show 4 * m + 2 + 1 = 4 * m + 3 by omega]; simp [T4, T3, T2, T1]
      · left; change label (4 * m + 2, 1) % 2 = label (4 * m + 2, 0) % 2; omega
    refine ⟨1 + (4 * k + 7 + 4 * m) + 5, ?_⟩
    exact steps_none_trans
      (steps_trans (by simp [steps, e1] : steps ((4 * k + 2, 0), S₀) 1 = some ((4 * k + 3, 0), Sa)) hS')
      (by simp [steps, d1, d2, d3, d4, d5])
  · -- x₀ = 4k + 3 (k ≥ 1)
    obtain ⟨k, hk1, rfl⟩ : ∃ k, 1 ≤ k ∧ x₀ = 4 * k + 3 := ⟨x₀ / 4, by omega, by omega⟩
    obtain ⟨S', hS', hr0', _⟩ := march_to_top k S₀
      (fun x hx => by rw [hr0_init]; omega)
      (fun hk => by omega)
      ((hr0_init _).mpr rfl)
      hr1_init
      h02_init
    have hr0'' : ∀ x, (x, 0) ∈ S' ↔ x < 4 * k + 2 ∨ x = 4 * k + 3 := by
      intro x; rw [hr0' x, hr0_init]; omega
    set m := k + 1
    have pm31 : label (4 * m + 3, 1) % 2 = 0 := (label_4q_left m 3 1).trans (by decide)
    have pm30 : label (4 * m + 3, 0) % 2 = 1 := (label_4q_left m 3 0).trans (by decide)
    have pm10 : label (4 * m + 1, 0) % 2 = 0 := (label_4q_left m 1 0).trans (by decide)
    have pm00 : label (4 * m, 0) % 2 = 1 := (label_4q_left m 0 0).trans (by decide)
    have pk20 : label (4 * k + 2, 0) % 2 = 0 := (label_4q_left k 2 0).trans (by decide)
    have pk10 : label (4 * k + 1, 0) % 2 = 0 := (label_4q_left k 1 0).trans (by decide)
    have pk21 : label (4 * k + 2, 1) % 2 = 0 := (label_4q_left k 2 1).trans (by decide)
    let T1 := insert (4 * m + 3, 0) S'
    let T2 := insert (4 * m + 1, 0) T1
    let T3 := insert (4 * m, 0) T2
    let T4 := insert (4 * k + 2, 0) T3
    have d1 : advance ((4 * m + 3, 1), S') = some ((4 * m + 3, 0), T1) := by
      simpa [T1] using adv_up (x := 4 * m + 3) (y := 1) (d := 1) S' (by omega) (by omega)
        (by change label (4 * m + 3, 0) % 2 ≠ label (4 * m + 3, 1) % 2; omega)
        (by change (4 * m + 3, 0) ∉ S'; rw [hr0'']; omega)
    have d2 : advance ((4 * m + 3, 0), T1) = some ((4 * m + 1, 0), T2) := by
      have := adv_left (x := 4 * m + 3) (y := 0) (d := 2) T1 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * m + 3 - 2 = 4 * m + 1 by omega]; omega)
        (by
          rw [show 4 * m + 3 - 2 = 4 * m + 1 by omega]
          simp only [T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T2, show 4 * m + 3 - 2 = 4 * m + 1 by omega] using this
    have d3 : advance ((4 * m + 1, 0), T2) = some ((4 * m, 0), T3) := by
      have := adv_left (x := 4 * m + 1) (y := 0) (d := 1) T2 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * m + 1 - 1 = 4 * m by omega]; omega)
        (by
          rw [show 4 * m + 1 - 1 = 4 * m by omega]
          simp only [T2, T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T3, show 4 * m + 1 - 1 = 4 * m by omega] using this
    have d4 : advance ((4 * m, 0), T3) = some ((4 * k + 2, 0), T4) := by
      have := adv_left (x := 4 * m) (y := 0) (d := 2) T3 (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * m - 2 = 4 * k + 2 by omega]; omega)
        (by
          rw [show 4 * m - 2 = 4 * k + 2 by omega]
          simp only [T3, T2, T1, Finset.mem_insert, Prod.mk.injEq, hr0'']; omega)
      simpa [T4, show 4 * m - 2 = 4 * k + 2 by omega] using this
    have d5 : advance ((4 * k + 2, 0), T4) = none := by
      apply adv_none (d := 1) T4 (by omega) (fun h => by omega)
      · intro _; left; rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; omega
      · right; rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega]
        simp [T4, T3, T2, T1, hr0'']
      · left; change label (4 * k + 2, 1) % 2 = label (4 * k + 2, 0) % 2; omega
    refine ⟨(4 * k + 7 + 4 * m) + 5, ?_⟩
    exact steps_none_trans hS' (by simp [steps, d1, d2, d3, d4, d5])

/-! ## Case D: Row `y = 1` (`x₀ ≥ 1`) terminates -/

lemma row2_left_block : ∀ m : ℕ, ∀ S : Finset Square,
    (∀ x : ℕ, x ≤ 4 * m + 5 → (x, 0) ∈ S) →
    (∀ x : ℕ, x ≤ 4 * m + 5 → (x, 1) ∈ S) →
    (∀ x : ℕ, 1 ≤ x → x < 4 * m + 4 → (x, 2) ∉ S) →
    ∃ S' : Finset Square,
      steps ((4 * m + 5, 2), S) (4 * m) = some ((5, 2), S') ∧
      (∀ x : ℕ, (x, 2) ∈ S' ↔ (x, 2) ∈ S ∨ (4 ≤ x ∧ x < 4 * m + 4)) ∧
      (∀ q : Square, q.2 ≠ 2 → (q ∈ S' ↔ q ∈ S)) := by
  intro m
  induction m with
  | zero =>
    intro S _ _ _
    exact ⟨S, rfl, fun x => ⟨Or.inl, fun h => h.elim id (fun h => by omega)⟩, fun _ _ => Iff.rfl⟩
  | succ m ih =>
    intro S h0 h1 h2
    have p3 : label (4 * m + 3, 2) % 2 = 0 := (label_4q_left m 3 2).trans (by decide)
    have p4 : label (4 * m + 4, 2) % 2 = 0 := (label_4q_left m 4 2).trans (by decide)
    have p5 : label (4 * m + 5, 2) % 2 = 1 := (label_4q_left m 5 2).trans (by decide)
    have p6 : label (4 * m + 6, 2) % 2 = 1 := (label_4q_left m 6 2).trans (by decide)
    have p7 : label (4 * m + 7, 2) % 2 = 0 := (label_4q_left m 7 2).trans (by decide)
    have p9 : label (4 * m + 9, 2) % 2 = 1 := (label_4q_left m 9 2).trans (by decide)
    let S1 := insert (4 * m + 7, 2) S
    let S2 := insert (4 * m + 6, 2) S1
    let S3 := insert (4 * m + 4, 2) S2
    let S4 := insert (4 * m + 5, 2) S3
    have g1 : advance ((4 * m + 9, 2), S) = some ((4 * m + 7, 2), S1) := by
      have := adv_left (x := 4 * m + 9) (y := 2) (d := 2) S (by omega)
        (fun _ => Or.inr (h0 _ (by omega))) (by omega)
        (by rw [show 4 * m + 9 - 2 = 4 * m + 7 by omega]; omega)
        (by rw [show 4 * m + 9 - 2 = 4 * m + 7 by omega]; exact h2 _ (by omega) (by omega))
      simpa [S1, show 4 * m + 9 - 2 = 4 * m + 7 by omega] using this
    have g2 : advance ((4 * m + 7, 2), S1) = some ((4 * m + 6, 2), S2) := by
      have := adv_left (x := 4 * m + 7) (y := 2) (d := 1) S1 (by omega)
        (fun _ => Or.inr (Finset.mem_insert_of_mem (h1 _ (by omega)))) (by omega)
        (by rw [show 4 * m + 7 - 1 = 4 * m + 6 by omega]; omega)
        (by
          rw [show 4 * m + 7 - 1 = 4 * m + 6 by omega]
          simp only [S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, h2 _ (by omega) (by omega)⟩)
      simpa [S2, show 4 * m + 7 - 1 = 4 * m + 6 by omega] using this
    have g3 : advance ((4 * m + 6, 2), S2) = some ((4 * m + 4, 2), S3) := by
      have := adv_left (x := 4 * m + 6) (y := 2) (d := 2) S2 (by omega)
        (fun _ => Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h0 _ (by omega))))) (by omega)
        (by rw [show 4 * m + 6 - 2 = 4 * m + 4 by omega]; omega)
        (by
          rw [show 4 * m + 6 - 2 = 4 * m + 4 by omega]
          simp only [S2, S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, fun _ => by omega, h2 _ (by omega) (by omega)⟩)
      simpa [S3, show 4 * m + 6 - 2 = 4 * m + 4 by omega] using this
    have g4 : advance ((4 * m + 4, 2), S3) = some ((4 * m + 5, 2), S4) := by
      have := adv_right (x := 4 * m + 4) (y := 2) (d := 1) S3 (by omega)
        (fun _ => Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h1 _ (by omega))))))
        (fun _ => Or.inl (by rw [show 4 * m + 4 - 1 = 4 * m + 3 by omega]; omega))
        (by rw [show 4 * m + 4 + 1 = 4 * m + 5 by omega]; omega)
        (by
          rw [show 4 * m + 4 + 1 = 4 * m + 5 by omega]
          simp only [S3, S2, S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, h2 _ (by omega) (by omega)⟩)
      simpa [S4, show 4 * m + 4 + 1 = 4 * m + 5 by omega] using this
    have h4 : steps ((4 * (m + 1) + 5, 2), S) 4 = some ((4 * m + 5, 2), S4) := by
      rw [show 4 * (m + 1) + 5 = 4 * m + 9 by omega]
      simp only [steps, Option.bind_some, g1, g2, g3, g4]
    have h2' : ∀ x, 1 ≤ x → x < 4 * m + 4 → (x, 2) ∉ S4 := by
      intro x hx1 hx2
      simp only [S4, S3, S2, S1, Finset.mem_insert, Prod.mk.injEq]; push_neg
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, h2 x hx1 (by omega)⟩
    obtain ⟨S', hS', hr2, hoth⟩ := ih S4
      (fun x hx => by simp [S4, S3, S2, S1, h0 x (by omega)])
      (fun x hx => by simp [S4, S3, S2, S1, h1 x (by omega)])
      h2'
    refine ⟨S', ?_, ?_, ?_⟩
    · have htot := steps_trans h4 hS'
      rwa [show 4 + 4 * m = 4 * (m + 1) by omega] at htot
    · intro x
      by_cases hS : (x, 2) ∈ S <;>
        simp [hr2 x, S4, S3, S2, S1, hS] <;> omega
    · intro q hq
      rw [hoth q hq]
      simp only [S4, S3, S2, S1, Finset.mem_insert]
      have hne : ∀ a : ℕ, q ≠ (a, 2) := fun a h => hq (by rw [h])
      simp [hne]

def vis22 : List Square :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0),
   (0, 1), (1, 1), (2, 1), (3, 1), (4, 1),
   (0, 2), (2, 2), (3, 2), (4, 2)]

lemma dead_from_22 (S : Finset Square)
    (h0 : ∀ u ≤ 4, (u, 0) ∈ S)
    (h1 : ∀ u ≤ 4, (u, 1) ∈ S)
    (h2 : ∀ u ≤ 4, (u, 2) ∈ S ↔ u ≠ 1)
    (h3 : ∀ u v, u ≤ 4 → 3 ≤ v → (u, v) ∉ S) :
    ∃ k, steps ((2, 2), S) k = none := by
  apply diesCheck_sound (fun q => decide (q.1 ≤ 4)) 15 (2, 2) vis22 S
  · intro ⟨u, v⟩ hok
    have hu : u ≤ 4 := by simpa using hok
    match v with
    | 0 =>
      have hm : (u, 0) ∈ vis22 := by
        have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      exact ⟨fun _ => hm, fun _ => h0 u hu⟩
    | 1 =>
      have hm : (u, 1) ∈ vis22 := by
        have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      exact ⟨fun _ => hm, fun _ => h1 u hu⟩
    | 2 =>
      rw [h2 u hu]
      have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    | v + 3 =>
      have hnotS : (u, v + 3) ∉ S := h3 u (v + 3) hu (by omega)
      have hnotV : (u, v + 3) ∉ vis22 := by
        simp [vis22]
      exact ⟨fun h => absurd h hnotS, fun h => absurd h hnotV⟩
  · decide

lemma dead_from_row1_4k3 (k : ℕ) (hk : 2 ≤ k) (S : Finset Square)
    (hr0 : ∀ x, (x, 0) ∉ S)
    (hr1_in : (4 * k + 3, 1) ∈ S)
    (hr1_lo : ∀ x, x < 4 * k + 3 → (x, 1) ∉ S)
    (hv2 : ∀ u v, u < 4 * k + 3 → 2 ≤ v → (u, v) ∉ S) :
    ∃ n, steps ((4 * k + 3, 1), S) n = none := by
  have pk31 : label (4 * k + 3, 1) % 2 = 0 := (label_4q_left k 3 1).trans (by decide)
  have pk30 : label (4 * k + 3, 0) % 2 = 1 := (label_4q_left k 3 0).trans (by decide)
  let S0 := insert (4 * k + 3, 0) S
  have step0 : advance ((4 * k + 3, 1), S) = some ((4 * k + 3, 0), S0) := by
    simpa [S0] using adv_up (x := 4 * k + 3) (y := 1) (d := 1) S (by omega) (by omega)
      (by change label (4 * k + 3, 0) % 2 ≠ label (4 * k + 3, 1) % 2; omega) (hr0 _)
  obtain ⟨S1, hS1, h1r0, h1oth⟩ := row0_left_block k S0
    (fun x hx => by simp only [S0, Finset.mem_insert, Prod.mk.injEq]; push_neg; exact ⟨fun _ => by omega, hr0 x⟩)
  obtain ⟨S2, hS2, h2r0, h2r1, h2r2, h2v3⟩ := row0_finish_and_turn S1
    (by rw [h1r0 0]; simp [S0, hr0 0])
    (by rw [h1r0 1]; simp [S0, hr0 1])
    (by rw [h1r0 2]; right; omega)
    (by rw [h1oth (0, 2) (by decide)]; simp only [S0, Finset.mem_insert, Prod.mk.injEq]; push_neg
        exact ⟨fun _ => by omega, hv2 0 2 (by omega) (by omega)⟩)
    (fun x hx => by
      rw [h1oth (x, 1) (by simp)]
      simp only [S0, Finset.mem_insert, Prod.mk.injEq]; push_neg
      exact ⟨fun _ => by omega, hr1_lo x (by omega)⟩)
  have h2r0' : ∀ x, (x, 0) ∈ S2 ↔ x < 4 * k + 2 ∨ x = 4 * k + 3 := by
    intro x; rw [h2r0 x, h1r0 x]; simp [S0, hr0 x]; omega
  have h2r1' : ∀ x, (x, 1) ∈ S2 ↔ (x, 1) ∈ S ∨ x ≤ 3 := by
    intro x; rw [h2r1 x, h1oth (x, 1) (by simp)]; simp [S0]
  have h2r2' : ∀ x, (x, 2) ∈ S2 ↔ (x, 2) ∈ S ∨ x = 0 := by
    intro x; rw [h2r2 x, h1oth (x, 2) (by simp)]; simp [S0]
  have h2v3' : ∀ q : Square, 3 ≤ q.2 → (q ∈ S2 ↔ q ∈ S) := by
    intro q hq; rw [h2v3 q hq, h1oth q (by omega)]
    simp only [S0, Finset.mem_insert]
    have : q ≠ (4 * k + 3, 0) := fun h => by rw [h] at hq; omega
    simp [this]
  -- March right along row 1 for k - 1 blocks, reaching (4*(k-1)+3, 1) = (4k-1, 1)
  set m := k - 1
  have hm1 : 1 ≤ m := by omega
  have hkm : k = m + 1 := by omega
  obtain ⟨S3, hS3, h3r1, h3oth⟩ := row1_right_block m S2
    (fun j hj => (h2r0' _).mpr (Or.inl (by omega)))
    (fun x hx => (h2r1' x).mpr (Or.inr (by omega)))
    (fun x h4 hx => by rw [h2r1' x]; push_neg; exact ⟨hr1_lo x (by omega), by omega⟩)
  have h3r0 : ∀ x, (x, 0) ∈ S3 ↔ x < 4 * k + 2 ∨ x = 4 * k + 3 := fun x => by
    rw [h3oth (x, 0) (by simp), h2r0' x]
  have h3r1' : ∀ x, (x, 1) ∈ S3 ↔ (x, 1) ∈ S ∨ x < 4 * m + 4 := fun x => by
    by_cases hS : (x, 1) ∈ S <;> simp [h3r1 x, h2r1' x, hS] <;> omega
  have h3r2 : ∀ x, (x, 2) ∈ S3 ↔ (x, 2) ∈ S ∨ x = 0 := fun x => by
    rw [h3oth (x, 2) (by simp), h2r2' x]
  have h3v3 : ∀ q : Square, 3 ≤ q.2 → (q ∈ S3 ↔ q ∈ S) := fun q hq => by
    rw [h3oth q (by omega), h2v3' q hq]
  -- 5 steps: (4m+3,1) -> (4m+4,1) -> (4m+6,1) -> (4m+5,1) -> (4m+5,3) -> (4m+5,2)
  have pm21 : label (4 * m + 2, 1) % 2 = 0 := (label_4q_left m 2 1).trans (by decide)
  have pm31 : label (4 * m + 3, 1) % 2 = 0 := (label_4q_left m 3 1).trans (by decide)
  have pm41 : label (4 * m + 4, 1) % 2 = 1 := (label_4q_left m 4 1).trans (by decide)
  have pm51 : label (4 * m + 5, 1) % 2 = 1 := (label_4q_left m 5 1).trans (by decide)
  have pm61 : label (4 * m + 6, 1) % 2 = 0 := (label_4q_left m 6 1).trans (by decide)
  have pm60 : label (4 * m + 6, 0) % 2 = 0 := (label_4q_left m 6 0).trans (by decide)
  have pm53 : label (4 * m + 5, 3) % 2 = 0 := (label_4q_left m 5 3).trans (by decide)
  have pm52 : label (4 * m + 5, 2) % 2 = 1 := (label_4q_left m 5 2).trans (by decide)
  let T1 := insert (4 * m + 4, 1) S3
  let T2 := insert (4 * m + 6, 1) T1
  let T3 := insert (4 * m + 5, 1) T2
  let T4 := insert (4 * m + 5, 3) T3
  let T5 := insert (4 * m + 5, 2) T4
  have f1 : advance ((4 * m + 3, 1), S3) = some ((4 * m + 4, 1), T1) := by
    have := adv_right (x := 4 * m + 3) (y := 1) (d := 1) S3 (by omega)
      (fun _ => Or.inr ((h3r0 _).mpr (Or.inl (by omega))))
      (fun _ => Or.inl (by rw [show 4 * m + 3 - 1 = 4 * m + 2 by omega]; omega))
      (by rw [show 4 * m + 3 + 1 = 4 * m + 4 by omega]; omega)
      (by rw [show 4 * m + 3 + 1 = 4 * m + 4 by omega, h3r1']; push_neg; exact ⟨hr1_lo _ (by omega), by omega⟩)
    simpa [T1, show 4 * m + 3 + 1 = 4 * m + 4 by omega] using this
  have f2 : advance ((4 * m + 4, 1), T1) = some ((4 * m + 6, 1), T2) := by
    have := adv_right (x := 4 * m + 4) (y := 1) (d := 2) T1 (by omega)
      (fun h => by omega)
      (fun _ => Or.inr (Finset.mem_insert_of_mem ((h3r1' _).mpr (Or.inr (by omega)))))
      (by rw [show 4 * m + 4 + 2 = 4 * m + 6 by omega]; omega)
      (by
        rw [show 4 * m + 4 + 2 = 4 * m + 6 by omega]
        simp only [T1, Finset.mem_insert, Prod.mk.injEq, h3r1']; push_neg
        exact ⟨fun _ => by omega, hr1_lo _ (by omega), by omega⟩)
    simpa [T2, show 4 * m + 4 + 2 = 4 * m + 6 by omega] using this
  have f3 : advance ((4 * m + 6, 1), T2) = some ((4 * m + 5, 1), T3) := by
    have := adv_left (x := 4 * m + 6) (y := 1) (d := 1) T2 (by omega)
      (fun _ => Or.inl (by change label (4 * m + 6, 0) % 2 = label (4 * m + 6, 1) % 2; omega)) (by omega)
      (by rw [show 4 * m + 6 - 1 = 4 * m + 5 by omega]; omega)
      (by
        rw [show 4 * m + 6 - 1 = 4 * m + 5 by omega]
        simp only [T2, T1, Finset.mem_insert, Prod.mk.injEq, h3r1']; push_neg
        exact ⟨fun _ => by omega, fun _ => by omega, hr1_lo _ (by omega), by omega⟩)
    simpa [T3, show 4 * m + 6 - 1 = 4 * m + 5 by omega] using this
  have f4 : advance ((4 * m + 5, 1), T3) = some ((4 * m + 5, 3), T4) := by
    have := adv_down (x := 4 * m + 5) (y := 1) (d := 2) T3 (by omega)
      (fun h => by omega)
      (fun _ => Or.inr (by
        simp only [T3, T2, T1, Finset.mem_insert, h3r1']; right; right; right; exact Or.inr (by omega)))
      (Or.inr (by
        simp only [T3, T2, T1, Finset.mem_insert, h3r1']; right; right; right
        left; rwa [show 4 * m + 5 + 2 = 4 * k + 3 by omega]))
      (by change label (4 * m + 5, 3) % 2 ≠ label (4 * m + 5, 1) % 2; omega)
      (by
        change (4 * m + 5, 3) ∉ T3
        simp only [T3, T2, T1, Finset.mem_insert, Prod.mk.injEq, h3v3 (4 * m + 5, 3) (by simp)]
        push_neg
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, hv2 (4 * m + 5) 3 (by omega) (by omega)⟩)
    simpa [T4] using this
  have f5 : advance ((4 * m + 5, 3), T4) = some ((4 * m + 5, 2), T5) := by
    have := adv_up (x := 4 * m + 5) (y := 3) (d := 1) T4 (by omega) (by omega)
      (by change label (4 * m + 5, 2) % 2 ≠ label (4 * m + 5, 3) % 2; omega)
      (by
        change (4 * m + 5, 2) ∉ T4
        simp only [T4, T3, T2, T1, Finset.mem_insert, Prod.mk.injEq, h3r2]
        push_neg
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
          hv2 _ 2 (by omega) (by omega), by omega⟩)
    simpa [T5] using this
  -- Row-2 left march from (4m+5, 2) to (5, 2)
  obtain ⟨S4, hS4, h4r2, h4oth⟩ := row2_left_block m T5
    (fun x hx => by
      simp only [T5, T4, T3, T2, T1, Finset.mem_insert, h3r0]
      right; right; right; right; right; exact Or.inl (by omega))
    (fun x hx => by
      by_cases hlt : x < 4 * m + 4
      · simp only [T5, T4, T3, T2, T1, Finset.mem_insert, h3r1']
        right; right; right; right; right; exact Or.inr hlt
      · have : x = 4 * m + 4 ∨ x = 4 * m + 5 := by omega
        rcases this with rfl | rfl <;> simp [T5, T4, T3, T2, T1])
    (fun x hx1 hx2 => by
      simp only [T5, T4, T3, T2, T1, Finset.mem_insert, Prod.mk.injEq, h3r2]
      push_neg
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, hv2 x 2 (by omega) (by omega), by omega⟩)
  -- 2 steps: (5, 2) -> (3, 2) -> (2, 2)
  let U1 := insert (3, 2) S4
  let U2 := insert (2, 2) U1
  have e50 : (5, 0) ∈ S4 := by
    rw [h4oth (5, 0) (by decide)]
    simp only [T5, T4, T3, T2, T1, Finset.mem_insert, h3r0]
    right; right; right; right; right; exact Or.inl (by omega)
  have e31 : (3, 1) ∈ U1 := by
    apply Finset.mem_insert_of_mem
    rw [h4oth (3, 1) (by decide)]
    simp only [T5, T4, T3, T2, T1, Finset.mem_insert, h3r1']
    right; right; right; right; right; exact Or.inr (by omega)
  have r2_not : ∀ x, 1 ≤ x → x ≤ 3 → (x, 2) ∉ S4 := by
    intro x hx1 hx3
    rw [h4r2 x]
    simp only [T5, T4, T3, T2, T1, Finset.mem_insert, Prod.mk.injEq, h3r2]
    push_neg
    exact ⟨⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
      fun _ => by omega, hv2 x 2 (by omega) (by omega), by omega⟩, fun _ => by omega⟩
  have z1 : advance ((5, 2), S4) = some ((3, 2), U1) := by
    simpa [U1] using adv_left (x := 5) (y := 2) (d := 2) S4 (by decide)
      (fun _ => Or.inr e50) (by omega) (by decide) (r2_not 3 (by omega) (by omega))
  have z2 : advance ((3, 2), U1) = some ((2, 2), U2) := by
    simpa [U2] using adv_left (x := 3) (y := 2) (d := 1) U1 (by decide)
      (fun _ => Or.inr e31) (by omega) (by decide)
      (by simp only [U1, Finset.mem_insert, Prod.mk.injEq]; push_neg
          exact ⟨fun _ => by omega, r2_not 2 (by omega) (by omega)⟩)
  -- Local termination from (2, 2)
  obtain ⟨nd, hnd⟩ := dead_from_22 U2
    (fun u hu => by
      simp only [U2, U1, Finset.mem_insert]; right; right
      rw [h4oth (u, 0) (by simp)]
      simp only [T5, T4, T3, T2, T1, Finset.mem_insert, h3r0]
      right; right; right; right; right; exact Or.inl (by omega))
    (fun u hu => by
      simp only [U2, U1, Finset.mem_insert]; right; right
      rw [h4oth (u, 1) (by simp)]
      simp only [T5, T4, T3, T2, T1, Finset.mem_insert, h3r1']
      right; right; right; right; right; exact Or.inr (by omega))
    (fun u hu => by
      simp only [U2, U1, Finset.mem_insert, Prod.mk.injEq, and_true, h4r2 u,
        T5, T4, T3, T2, T1, h3r2]
      have hnu : (u, 2) ∉ S := hv2 u 2 (by omega) (by omega)
      constructor
      · rintro (rfl | rfl | (rfl | h | h | h | h | h | rfl) | ⟨h4, _⟩) <;>
          first | omega | (exfalso; exact hnu h) | (simp at h; omega)
      · intro hne
        have : u = 0 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · right; right; left; right; right; right; right; right; right; rfl
        · left; rfl
        · right; left; rfl
        · right; right; right; omega)
    (fun u v hu hv => by
      simp only [U2, U1, Finset.mem_insert, Prod.mk.injEq]; push_neg
      refine ⟨fun _ => by omega, fun _ => by omega, ?_⟩
      rw [h4oth (u, v) (by omega)]
      simp only [T5, T4, T3, T2, T1, Finset.mem_insert, Prod.mk.injEq, h3v3 (u, v) hv]; push_neg
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
        fun _ => by omega, hv2 u v (by omega) (by omega)⟩)
  have hall : steps ((4 * k + 3, 1), S) (1 + (4 * k + 7 + 4 * m) + 5 + 4 * m + 2) = some ((2, 2), U2) := by
    have hA : steps ((4 * k + 3, 1), S) 1 = some ((4 * k + 3, 0), S0) := by simp [steps, step0]
    have hB : steps ((4 * k + 3, 0), S0) (4 * k + 7 + 4 * m) = some ((4 * m + 3, 1), S3) :=
      steps_trans (steps_trans hS1 hS2) hS3
    have hC : steps ((4 * m + 3, 1), S3) 5 = some ((4 * m + 5, 2), T5) := by
      simp [steps, f1, f2, f3, f4, f5]
    have hD : steps ((5, 2), S4) 2 = some ((2, 2), U2) := by simp [steps, z1, z2]
    exact steps_trans (steps_trans (steps_trans (steps_trans hA hB) hC) hS4) hD
  exact ⟨1 + (4 * k + 7 + 4 * m) + 5 + 4 * m + 2 + nd, steps_none_trans hall hnd⟩

lemma case_row1 (x₀ : ℕ) (hx : 1 ≤ x₀) (S₀ : Finset Square) (hinv : InteriorInv (x₀, 1) S₀) :
    ∃ k, steps ((x₀, 1), S₀) k = none := by
  by_cases hsmall : x₀ ≤ 10 ∨ x₀ = 12
  · rcases hsmall with h10 | rfl
    · have : x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 3 ∨ x₀ = 4 ∨ x₀ = 5 ∨ x₀ = 6 ∨ x₀ = 7 ∨ x₀ = 8 ∨ x₀ = 9 ∨ x₀ = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact small_boundary_dead 1 1 S₀ hinv 10 (by decide)
      · exact small_boundary_dead 2 1 S₀ hinv 10 (by decide)
      · exact small_boundary_dead 3 1 S₀ hinv 10 (by decide)
      · exact small_boundary_dead 4 1 S₀ hinv 12 (by decide)
      · exact small_boundary_dead 5 1 S₀ hinv 10 (by decide)
      · exact small_boundary_dead 6 1 S₀ hinv 10 (by decide)
      · exact small_boundary_dead 7 1 S₀ hinv 25 (by decide)
      · exact small_boundary_dead 8 1 S₀ hinv 12 (by decide)
      · exact small_boundary_dead 9 1 S₀ hinv 26 (by decide)
      · exact small_boundary_dead 10 1 S₀ hinv 26 (by decide)
    · exact small_boundary_dead 12 1 S₀ hinv 28 (by decide)
  have hx11 : 11 ≤ x₀ ∧ x₀ ≠ 12 := by omega
  obtain ⟨hself, hrest⟩ := hinv
  have hr0_init : ∀ x, (x, 0) ∉ S₀ := by
    intro x hmem; rcases hrest (x, 0) hmem with h1 | h2
    · simp at h1
    · omega
  have hr1_init : ∀ x, (x, 1) ∈ S₀ ↔ x = x₀ := by
    intro x
    constructor
    · intro hmem; rcases hrest (x, 1) hmem with h1 | h2
      · simpa using h1
      · omega
    · intro h; rw [h]; exact hself
  have hv2_init : ∀ u v, u < x₀ → 2 ≤ v → (u, v) ∉ S₀ := by
    intro u v hu _ hmem; rcases hrest (u, v) hmem with h1 | h2
    · simp at h1; omega
    · omega
  -- Split into 4 residues: 4k+3, 4k+5, 4k+6, 4k+8 with k ≥ 2
  have hmod : x₀ % 4 = 3 ∨ x₀ % 4 = 1 ∨ x₀ % 4 = 2 ∨ x₀ % 4 = 0 := by omega
  rcases hmod with hm | hm | hm | hm
  · obtain ⟨k, hk, rfl⟩ : ∃ k, 2 ≤ k ∧ x₀ = 4 * k + 3 := ⟨x₀ / 4, by omega, by omega⟩
    exact dead_from_row1_4k3 k hk S₀ hr0_init hself
      (fun x hx => by rw [hr1_init]; omega) hv2_init
  · obtain ⟨k, hk, rfl⟩ : ∃ k, 2 ≤ k ∧ x₀ = 4 * k + 5 := ⟨x₀ / 4 - 1, by omega, by omega⟩
    have p3 : label (4 * k + 3, 1) % 2 = 0 := (label_4q_left k 3 1).trans (by decide)
    have p5 : label (4 * k + 5, 1) % 2 = 1 := (label_4q_left k 5 1).trans (by decide)
    let Sa := insert (4 * k + 3, 1) S₀
    have e1 : advance ((4 * k + 5, 1), S₀) = some ((4 * k + 3, 1), Sa) := by
      have := adv_left (x := 4 * k + 5) (y := 1) (d := 2) S₀ (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 5 - 2 = 4 * k + 3 by omega]; omega)
        (by rw [show 4 * k + 5 - 2 = 4 * k + 3 by omega, hr1_init]; omega)
      simpa [Sa, show 4 * k + 5 - 2 = 4 * k + 3 by omega] using this
    obtain ⟨n, hn⟩ := dead_from_row1_4k3 k hk Sa
      (fun x => by simp [Sa, hr0_init x])
      (by simp [Sa])
      (fun x hx => by simp only [Sa, Finset.mem_insert, Prod.mk.injEq, hr1_init]; omega)
      (fun u v hu hv => by simp only [Sa, Finset.mem_insert, Prod.mk.injEq]; push_neg
                           exact ⟨fun _ => by omega, hv2_init u v (by omega) hv⟩)
    exact ⟨1 + n, steps_none_trans (by simp [steps, e1]) hn⟩
  · obtain ⟨k, hk, rfl⟩ : ∃ k, 2 ≤ k ∧ x₀ = 4 * k + 6 := ⟨x₀ / 4 - 1, by omega, by omega⟩
    have p3 : label (4 * k + 3, 1) % 2 = 0 := (label_4q_left k 3 1).trans (by decide)
    have p5 : label (4 * k + 5, 1) % 2 = 1 := (label_4q_left k 5 1).trans (by decide)
    have p6 : label (4 * k + 6, 1) % 2 = 0 := (label_4q_left k 6 1).trans (by decide)
    have p60 : label (4 * k + 6, 0) % 2 = 0 := (label_4q_left k 6 0).trans (by decide)
    let Sa := insert (4 * k + 5, 1) S₀
    let Sb := insert (4 * k + 3, 1) Sa
    have e1 : advance ((4 * k + 6, 1), S₀) = some ((4 * k + 5, 1), Sa) := by
      have := adv_left (x := 4 * k + 6) (y := 1) (d := 1) S₀ (by omega)
        (fun _ => Or.inl (by change label (4 * k + 6, 0) % 2 = label (4 * k + 6, 1) % 2; omega)) (by omega)
        (by rw [show 4 * k + 6 - 1 = 4 * k + 5 by omega]; omega)
        (by rw [show 4 * k + 6 - 1 = 4 * k + 5 by omega, hr1_init]; omega)
      simpa [Sa, show 4 * k + 6 - 1 = 4 * k + 5 by omega] using this
    have e2 : advance ((4 * k + 5, 1), Sa) = some ((4 * k + 3, 1), Sb) := by
      have := adv_left (x := 4 * k + 5) (y := 1) (d := 2) Sa (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 5 - 2 = 4 * k + 3 by omega]; omega)
        (by
          rw [show 4 * k + 5 - 2 = 4 * k + 3 by omega]
          simp only [Sa, Finset.mem_insert, Prod.mk.injEq, hr1_init]; omega)
      simpa [Sb, show 4 * k + 5 - 2 = 4 * k + 3 by omega] using this
    obtain ⟨n, hn⟩ := dead_from_row1_4k3 k hk Sb
      (fun x => by simp [Sb, Sa, hr0_init x])
      (by simp [Sb])
      (fun x hx => by simp only [Sb, Sa, Finset.mem_insert, Prod.mk.injEq, hr1_init]; omega)
      (fun u v hu hv => by simp only [Sb, Sa, Finset.mem_insert, Prod.mk.injEq]; push_neg
                           exact ⟨fun _ => by omega, fun _ => by omega, hv2_init u v (by omega) hv⟩)
    exact ⟨2 + n, steps_none_trans (by simp [steps, e1, e2]) hn⟩
  · obtain ⟨k, hk, rfl⟩ : ∃ k, 2 ≤ k ∧ x₀ = 4 * k + 8 := ⟨x₀ / 4 - 2, by omega, by omega⟩
    have p3 : label (4 * k + 3, 1) % 2 = 0 := (label_4q_left k 3 1).trans (by decide)
    have p5 : label (4 * k + 5, 1) % 2 = 1 := (label_4q_left k 5 1).trans (by decide)
    have p6 : label (4 * k + 6, 1) % 2 = 0 := (label_4q_left k 6 1).trans (by decide)
    have p8 : label (4 * k + 8, 1) % 2 = 1 := (label_4q_left k 8 1).trans (by decide)
    have p60 : label (4 * k + 6, 0) % 2 = 0 := (label_4q_left k 6 0).trans (by decide)
    let Sa := insert (4 * k + 6, 1) S₀
    let Sb := insert (4 * k + 5, 1) Sa
    let Sc := insert (4 * k + 3, 1) Sb
    have e1 : advance ((4 * k + 8, 1), S₀) = some ((4 * k + 6, 1), Sa) := by
      have := adv_left (x := 4 * k + 8) (y := 1) (d := 2) S₀ (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 8 - 2 = 4 * k + 6 by omega]; omega)
        (by rw [show 4 * k + 8 - 2 = 4 * k + 6 by omega, hr1_init]; omega)
      simpa [Sa, show 4 * k + 8 - 2 = 4 * k + 6 by omega] using this
    have e2 : advance ((4 * k + 6, 1), Sa) = some ((4 * k + 5, 1), Sb) := by
      have := adv_left (x := 4 * k + 6) (y := 1) (d := 1) Sa (by omega)
        (fun _ => Or.inl (by change label (4 * k + 6, 0) % 2 = label (4 * k + 6, 1) % 2; omega)) (by omega)
        (by rw [show 4 * k + 6 - 1 = 4 * k + 5 by omega]; omega)
        (by
          rw [show 4 * k + 6 - 1 = 4 * k + 5 by omega]
          simp only [Sa, Finset.mem_insert, Prod.mk.injEq, hr1_init]; omega)
      simpa [Sb, show 4 * k + 6 - 1 = 4 * k + 5 by omega] using this
    have e3 : advance ((4 * k + 5, 1), Sb) = some ((4 * k + 3, 1), Sc) := by
      have := adv_left (x := 4 * k + 5) (y := 1) (d := 2) Sb (by omega) (fun h => by omega) (by omega)
        (by rw [show 4 * k + 5 - 2 = 4 * k + 3 by omega]; omega)
        (by
          rw [show 4 * k + 5 - 2 = 4 * k + 3 by omega]
          simp only [Sb, Sa, Finset.mem_insert, Prod.mk.injEq, hr1_init]; omega)
      simpa [Sc, show 4 * k + 5 - 2 = 4 * k + 3 by omega] using this
    obtain ⟨n, hn⟩ := dead_from_row1_4k3 k hk Sc
      (fun x => by simp [Sc, Sb, Sa, hr0_init x])
      (by simp [Sc])
      (fun x hx => by simp only [Sc, Sb, Sa, Finset.mem_insert, Prod.mk.injEq, hr1_init]; omega)
      (fun u v hu hv => by simp only [Sc, Sb, Sa, Finset.mem_insert, Prod.mk.injEq]; push_neg
                           exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, hv2_init u v (by omega) hv⟩)
    exact ⟨3 + n, steps_none_trans (by simp [steps, e1, e2, e3]) hn⟩

/-! ## Main theorem -/

lemma dead_00 : ¬ Infinite (0, 0) := by
  intro hinf
  have h := hinf 20
  have hnone : squareAt (0, 0) 20 = none := by decide
  simp [hnone] at h

theorem main_proof :
    Infinite (1, 0) ∧
    ∀ p : Square, Infinite p →
      ∃ t : ℕ, squareAt p t = some (1, 0) ∧
        (∀ n < t, ∀ x : ℕ, squareAt p n ≠ some (x, 0)) ∧
        ∀ n, squareAt p (t + n) = squareAt (1, 0) n := by
  refine ⟨infinite_one_zero, ?_⟩
  intro p hinf
  obtain ⟨t, ⟨x₀, y₀⟩, S₀, hrun, hbd, hnot0, hinv, ht0, htpos⟩ := interior_descent p
  rcases hbd with hx0 | hy0 | hy1
  · -- x₀ = 0
    subst hx0
    by_cases hyz : y₀ = 0
    · subst hyz
      have htzero : t = 0 := by
        by_contra hne
        exact htpos (by omega) ⟨rfl, by omega⟩
      obtain ⟨hp0, _⟩ := ht0 htzero
      have : p = (0, 0) := hp0.symm
      subst this
      exact absurd hinf dead_00
    · obtain ⟨k, hk⟩ := case_col0 y₀ (by omega) S₀ hinv
      exact absurd hinf (not_infinite_of_steps_none hrun hk)
  · -- y₀ = 0
    subst hy0
    by_cases hx1 : x₀ = 1
    · subst hx1
      have hS0 : ∀ x : ℕ, (x, 0) ∈ S₀ ↔ x = 1 := by
        intro x
        constructor
        · intro hmem
          rcases hinv.2 (x, 0) hmem with h1 | h2
          · simpa using h1
          · omega
        · intro h; rw [h]; exact hinv.1
      refine ⟨t, by simp [squareAt, hrun], hnot0, ?_⟩
      intro n
      have h1 : squareAt p (t + n) = some (topPos n) := by
        rw [squareAt, run_eq_steps, steps_add, ← run_eq_steps, hrun, Option.bind_some]
        exact row0_right_pos S₀ hS0 n
      have h2 : squareAt (1, 0) n = some (topPos n) := by
        simp only [squareAt, run_eq_steps]
        exact row0_right_pos {(1, 0)} (by simp) n
      rw [h1, h2]
    · by_cases hxz : x₀ = 0
      · subst hxz
        have htzero : t = 0 := by
          by_contra hne
          exact htpos (by omega) ⟨rfl, by omega⟩
        obtain ⟨hp0, _⟩ := ht0 htzero
        have : p = (0, 0) := hp0.symm
        subst this
        exact absurd hinf dead_00
      · obtain ⟨k, hk⟩ := case_row0 x₀ (by omega) S₀ hinv
        exact absurd hinf (not_infinite_of_steps_none hrun hk)
  · -- y₀ = 1
    subst hy1
    by_cases hxz : x₀ = 0
    · subst hxz
      obtain ⟨k, hk⟩ := case_col0 1 (by omega) S₀ hinv
      exact absurd hinf (not_infinite_of_steps_none hrun hk)
    · obtain ⟨k, hk⟩ := case_row1 x₀ (by omega) S₀ hinv
      exact absurd hinf (not_infinite_of_steps_none hrun hk)

end OMA.A324274Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a324274.main :=
  OMA.A324274Proof.main_proof
