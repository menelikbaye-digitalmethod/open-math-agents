import OMAStatements.S_oeis_a316232

open OMA.S_oeis_a316232

/-- Every diagonal reachable in at most this many moves has coordinate above 64. -/
private def aboveBound (p : ℕ × ℕ) := decide (p.1 ≠ p.2 ∨ 64 < p.1)

private def safe : ℕ → ℕ × ℕ → Bool
  | 0, p => aboveBound p
  | d + 1, p => aboveBound p && safe d (move p false) && safe d (move p true)

private lemma above {p : ℕ × ℕ} {m d : ℕ} (moves : List Bool)
    (hd : moves.length ≤ d) (hs : safe d p) (hm : follow p moves = (m, m)) : 64 < m := by
  induction d generalizing p moves with
  | zero =>
    have : moves = [] := List.length_eq_zero_iff.mp (by omega)
    subst moves
    change p = (m, m) at hm
    simpa [hm, safe, aboveBound] using hs
  | succ d ih =>
    rw [safe] at hs
    simp only [Bool.and_eq_true] at hs
    cases moves with
    | nil =>
      change p = (m, m) at hm
      simpa [hm, aboveBound] using hs.1.1
    | cons b bs =>
      have hb : bs.length ≤ d := by simpa using hd
      cases b
      · exact ih bs hb hs.1.2 hm
      · exact ih bs hb hs.2 hm

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316232.main) := by
  intro claim
  have fast : reaches 18 0 8 80 :=
    ⟨[true, false, false, true, false, false, false, false], rfl, rfl⟩
  have small : reaches 18 0 18 64 :=
    ⟨List.replicate 11 false ++ true :: List.replicate 6 false, rfl, rfl⟩
  have hd : a304027 18 0 ≤ 8 := Nat.sInf_le (show ∃ m, reaches 18 0 8 m from ⟨80, fast⟩)
  have hex : ∃ m, reaches 18 0 (a304027 18 0) m :=
    Nat.sInf_mem (show {d | ∃ m, reaches 18 0 d m}.Nonempty from ⟨8, 80, fast⟩)
  obtain ⟨moves, hlen, hend⟩ := (Nat.sInf_mem hex : reaches 18 0 (a304027 18 0) (T 18 0))
  have lower : 64 < T 18 0 := above moves (hlen.trans_le hd) (by decide : safe 8 (18, 0)) hend
  exact lower.not_ge ((claim 18 0 (by decide)).2 (show ∃ d, reaches 18 0 d 64 from ⟨18, small⟩))
