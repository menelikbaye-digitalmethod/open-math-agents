import FormalConjectures.OEIS.«260194»

/-!
Disproof of OEIS A260194 via a finite modular certificate: starting from any `(x, 1, 1)` with `x > 0`,
within 36 steps the sequence returns to `(x', 1, 1)` without ever taking a jump larger than 89.
-/

namespace A260194Proof

private abbrev Step := ℕ × ℕ × ℕ
private abbrev State := ℕ × ℕ × ℕ

private def next : State → State
  | (x, d, e) => let g := Nat.gcd x (d + e); (x + g, g, d)

private def run : ℕ → State → State
  | 0, s => s
  | n + 1, s => run n (next s)

private lemma run_add (i j : ℕ) (s : State) : run (i + j) s = run j (run i s) := by
  induction i generalizing s with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add, run, run, ih]

private def Good (s : State) : Prop :=
  ∃ k, (run k s).2 = (1, 1) ∧ ∀ j ≤ k, (run j s).2.1 ≤ 89

private lemma Good.one (x : ℕ) : Good (x, 1, 1) :=
  ⟨0, rfl, fun j hj => by rw [Nat.le_zero.mp hj]; exact (by decide : 1 ≤ 89)⟩

private def Holds (x : ℕ) (hs : List Step) : Prop :=
  ∀ s ∈ hs, Nat.gcd (x + s.1) s.2.1 = s.2.2

private def compatible (m r : ℕ) (s : Step) : Bool :=
  Nat.gcd (r + s.1) (Nat.gcd m s.2.1) == Nat.gcd s.2.2 m

private def impossible (m : ℕ) (hs : List Step) : Bool :=
  0 < m && (List.range m).all fun r => !(hs.all (compatible m r))

private def ms : List ℕ := [8,9,5,7,3,27,4,32,11,13,16,25,64,17,19,23,49,31,2,29]

private def chk : ℕ → ℕ → ℕ → ℕ → List Step → Bool
  | 0, _, d, e, hs => d == 1 && e == 1 || ms.any (impossible · hs)
  | n + 1, o, d, e, hs => d == 1 && e == 1 || ms.any (impossible · hs) ||
    d ≤ 89 && ((List.range' 1 (d + e)).filter (fun f => (d + e) % f == 0)).all
      fun f => chk n (o + f) f d ((o, d + e, f) :: hs)

private lemma gcd_mod_left (x d : ℕ) : Nat.gcd x d = Nat.gcd (x % d) d := by
  rw [Nat.gcd_comm, Nat.gcd_rec]

private lemma impossible_false {m x : ℕ} {hs : List Step}
    (hb : impossible m hs = true) (h : Holds x hs) : False := by
  simp only [impossible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', Bool.eq_false_iff] at hb
  refine hb.2 (x % m) (Nat.mod_lt _ hb.1) (List.all_eq_true.mpr fun s hm => ?_)
  simp only [compatible, beq_iff_eq]
  rw [gcd_mod_left, Nat.add_mod (x % m), Nat.mod_mod_of_dvd x (Nat.gcd_dvd_left m s.2.1),
    ← Nat.add_mod, ← gcd_mod_left, Nat.gcd_comm m s.2.1, ← Nat.gcd_assoc, h s hm]

private lemma chk_correct (n o d e x : ℕ) (hs : List Step)
    (hx : 0 < x) (hd : 0 < d) (he : 0 < e) (h : Holds x hs)
    (hc : chk n o d e hs = true) : Good (x + o, d, e) := by
  induction n generalizing o d e hs with
  | zero =>
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨_, -, hm⟩
    · exact Good.one _
    · exact (impossible_false hm h).elim
  | succ n ih =>
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_filter, List.mem_range'_1] at hc
    rcases hc with (⟨rfl, rfl⟩ | ⟨_, -, hm⟩) | ⟨hbd, hcs⟩
    · exact Good.one _
    · exact (impossible_false hm h).elim
    · let f := Nat.gcd (x + o) (d + e)
      have hf : 0 < f := Nat.gcd_pos_of_pos_left _ (by omega)
      have hfl : f ≤ d + e := Nat.gcd_le_right _ (by omega)
      have hnext : Holds x ((o, d + e, f) :: hs) := fun s hm => by
        rcases List.mem_cons.mp hm with rfl | ht
        · rfl
        · exact h s ht
      obtain ⟨k, hke, hkb⟩ := ih (o + f) f d ((o, d + e, f) :: hs) hf hd hnext
        (hcs f ⟨⟨by omega, by omega⟩, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩)
      refine ⟨k + 1, ?_, fun j hj => ?_⟩
      · simpa only [run, next, Nat.add_assoc] using hke
      · cases j with
        | zero => exact hbd
        | succ j => simpa only [run, next, Nat.add_assoc] using hkb j (by omega)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private theorem tree_checked : chk 35 2 2 1 [(0, 2, 2)] = true := by decide +kernel

private lemma all_good (n x : ℕ) (hx : 0 < x) : (run n (x, 1, 1)).2.1 ≤ 89 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases n with
    | zero => exact (by decide : 1 ≤ 89)
    | succ n =>
      have hstep : Good (next (x, 1, 1)) := by
        rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h
        · have h2 : Nat.gcd x 2 = 2 := by rw [gcd_mod_left, h]; decide
          simpa [next, h2] using chk_correct 35 2 2 1 x [(0, 2, 2)] hx (by decide) (by decide)
            (fun s hm => by rw [List.mem_singleton.mp hm]; simpa using h2) tree_checked
        · have h1 : Nat.gcd x 2 = 1 := by rw [gcd_mod_left, h]; decide
          simpa [next, h1] using Good.one (x + 1)
      obtain ⟨k, hk, hb⟩ := hstep
      change (run n (next (x, 1, 1))).2.1 ≤ 89
      by_cases hnk : n ≤ k
      · exact hb n hnk
      · have hpos : ∀ j (s : State), 0 < s.1 → 0 < (run j s).1 := fun j => by
          induction j with
          | zero => intro _ h; exact h
          | succ j ihj => intro s hs; exact ihj _ (by cases s; dsimp [next]; omega)
        have hp : 0 < (run k (next (x, 1, 1))).1 := hpos k _ (by dsimp [next]; omega)
        have hr : run k (next (x, 1, 1)) = ((run k (next (x, 1, 1))).1, 1, 1) :=
          Prod.ext rfl hk
        rw [show n = k + (n - k) by omega, run_add, hr]
        exact ih (n - k) (by omega) _ hp

private lemma seq_match (n : ℕ) :
    let s := run n (3, 1, 1)
    s.1 = OeisA260194.a (n + 4) ∧
    OeisA260194.a (n + 4) = OeisA260194.a (n + 3) + s.2.1 ∧
    OeisA260194.a (n + 3) = OeisA260194.a (n + 2) + s.2.2 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hx, hd, he⟩ := ih
    dsimp only at hx hd he ⊢
    rw [run_add]
    rcases h : run n (3, 1, 1) with ⟨x, d, e⟩
    rw [h] at hx hd he
    dsimp only at hx hd he
    have hj : Nat.gcd x (d + e) = Nat.gcd (OeisA260194.a (n + 4)) (OeisA260194.a (n + 2)) := by
      rw [hx, show OeisA260194.a (n + 4) = OeisA260194.a (n + 2) + (d + e) by omega,
        Nat.gcd_add_self_left, Nat.add_comm (OeisA260194.a (n + 2)), Nat.gcd_add_self_left,
        Nat.gcd_comm]
    exact ⟨by simp only [run, next]; rw [hj, hx]; rfl, by simp only [run, next]; rw [hj]; rfl, hd⟩

theorem disproof : ¬ (type_of% @OeisA260194.conjecture) := by
  intro h
  obtain ⟨n, hn⟩ := h 90 (by decide)
  by_cases hsm : n < 3
  · interval_cases n <;> norm_num [OeisA260194.a] at hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have := (seq_match k).2.1
  have := all_good k 3 (by decide)
  change OeisA260194.a (k + 4) = OeisA260194.a (k + 3) + 90 at hn
  omega

end A260194Proof

theorem OMA.disproof : ¬ (type_of% @OeisA260194.conjecture) := A260194Proof.disproof
