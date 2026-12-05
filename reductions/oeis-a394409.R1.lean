import OMAStatements.S_oeis_a394409
import Mathlib

-- Reduction oeis-a394409.R1 of A394409: Pascal-like triangle read by rows: top entry is 2; thereafter fill in entries from top to bottom, alternating between left to righ
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: the greedy triangle exists (cells are enumerated along the alternating
-- traversal via `idx`; an unused multiple of the product of all earlier values is always
-- eligible, so the least eligible value exists), with `a 0 0 = 2` and the `IsLeast` condition.
-- Key observation behind the split: the FIRST cell of row r+1 has exactly one filled
-- neighbour, namely the LAST cell of row r, which is (r, r) for odd r and (r, 0) for even r.
-- H1 (core, open): every prime divides the last cell of infinitely many rows.
-- H2 (row-start argument): H1 implies surjectivity. If all w in [2, v) occur and a prime
--   p | v divides the last cell of a later row r, then v is eligible at the first cell of
--   row r+1 unless it already occurred, and every eligible value there is >= v, so that
--   cell equals v.
-- Numerics (199 rows): every prime p <= 113 divides between 2 and 20 row ends; the least
-- missing number is always a prime, entering at a row start.

open OMA.S_oeis_a394409

namespace OMA.R_oeis_a394409_R1

theorem idx_lt_iff {r c s d : ℕ} (hc : c ≤ r) (hd : d ≤ s) :
    s * s + (if s % 2 = 1 then d else s - d) < r * r + (if r % 2 = 1 then c else r - c) ↔
      Earlier r c s d := by
  unfold Earlier
  rcases lt_trichotomy s r with h | h | h
  · have h1 : (s + 1) * (s + 1) ≤ r * r := Nat.mul_le_mul h h
    have h2 : s * s + (if s % 2 = 1 then d else s - d) ≤ s * s + s := by
      split_ifs <;> omega
    have h3 : r * r ≤ r * r + (if r % 2 = 1 then c else r - c) := Nat.le_add_right _ _
    constructor
    · intro _; exact Or.inl h
    · intro _; nlinarith
  · subst h
    split_ifs <;> constructor <;> intro hh <;> (try rcases hh with hh | ⟨_, hh⟩) <;> omega
  · have h1 : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul h h
    have h2 : r * r + (if r % 2 = 1 then c else r - c) ≤ r * r + r := by
      split_ifs <;> omega
    have h3 : s * s ≤ s * s + (if s % 2 = 1 then d else s - d) := Nat.le_add_right _ _
    constructor
    · intro hh; nlinarith
    · rintro (hh | ⟨hh, _⟩) <;> omega

theorem earlier_antisymm {r c s d : ℕ} (h1 : ¬ Earlier r c s d) (h2 : ¬ Earlier s d r c) :
    s = r ∧ d = c := by
  unfold Earlier at h1 h2
  push Not at h1 h2
  have hs : s = r := by omega
  subst hs
  refine ⟨rfl, ?_⟩
  have a1 := h1.2 rfl
  have a2 := h2.2 rfl
  split_ifs at a1 a2 <;> omega

/-- The greedy triangle exists. -/
theorem exists_greedy : ∃ a : ℕ → ℕ → ℕ, a 0 0 = 2 ∧
    ∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c) := by
  classical
  -- position of a cell in the alternating traversal (with gaps)
  obtain ⟨I, hI⟩ : ∃ I : ℕ → ℕ → ℕ,
      ∀ r c, I r c = r * r + (if r % 2 = 1 then c else r - c) := ⟨_, fun _ _ => rfl⟩
  have hlt : ∀ {r c s d : ℕ}, c ≤ r → d ≤ s → (I s d < I r c ↔ Earlier r c s d) := by
    intro r c s d hc hd; rw [hI, hI]; exact idx_lt_iff hc hd
  have hinj : ∀ {r c s d : ℕ}, c ≤ r → d ≤ s → I s d = I r c → s = r ∧ d = c := by
    intro r c s d hc hd h
    exact earlier_antisymm ((hlt hc hd).not.1 (by omega)) ((hlt hd hc).not.1 (by omega))
  -- the greedy condition at traversal position `k`, given the earlier values `g`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → (ℕ → ℕ) → ℕ → Prop, ∀ k g v, P k g v ↔
      (2 ≤ v ∧ (∀ s d : ℕ, d ≤ s → I s d < k → g (I s d) ≠ v) ∧
        ∀ r c s d : ℕ, c ≤ r → d ≤ s → I r c = k → I s d < k →
          UpperOrSideNeighbor r c s d → 1 < Nat.gcd v (g (I s d))) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have Pcongr : ∀ {k : ℕ} {g h : ℕ → ℕ}, (∀ j < k, g j = h j) → ∀ v, P k g v ↔ P k h v := by
    intro k g h e v
    rw [hP, hP]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun s d hd hl => by rw [← e _ hl]; exact h2 s d hd hl,
        fun r c s d hc hd hk hl hn => by rw [← e _ hl]; exact h3 r c s d hc hd hk hl hn⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun s d hd hl => by rw [e _ hl]; exact h2 s d hd hl,
        fun r c s d hc hd hk hl hn => by rw [e _ hl]; exact h3 r c s d hc hd hk hl hn⟩
  have Pex : ∀ (k : ℕ) (g : ℕ → ℕ), (∀ j < k, 2 ≤ g j) → ∃ v, P k g v := by
    intro k g hg
    set M := ∏ j ∈ Finset.range k, g j
    set S := ∑ j ∈ Finset.range k, g j
    have hM : 0 < M := Finset.prod_pos (fun j hj => by
      have := hg j (Finset.mem_range.1 hj); omega)
    have hdvd : ∀ j < k, g j ∣ M := fun j hj =>
      Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hj)
    have hle : ∀ j < k, g j ≤ S := fun j hj =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    refine ⟨2 * M * (S + 1), (hP _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · have : 2 * 1 * 1 ≤ 2 * M * (S + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl hM) (by omega)
      omega
    · intro s d _ hl heq
      have h1 := hle _ hl
      have : 1 * (S + 1) ≤ (2 * M) * (S + 1) := Nat.mul_le_mul (by omega) le_rfl
      omega
    · intro r c s d _ _ _ hl _
      have h1 : g (I s d) ∣ 2 * M * (S + 1) :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (hdvd _ hl) _) _
      rw [Nat.gcd_eq_right h1]
      exact hg _ hl
  -- the values along the traversal, by strong recursion
  obtain ⟨F, hF⟩ : ∃ F : (n : ℕ) → ((m : ℕ) → m < n → ℕ) → ℕ, ∀ n ih, F n ih =
      if n = 0 then 2 else
        if h : ∃ v, P n (fun j => if hj : j < n then ih j hj else 0) v then Nat.find h
        else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ n, G n = if n = 0 then 2 else
      if h : ∃ v, P n G v then Nat.find h else 0 := by
    refine ⟨fun n => Nat.strongRec (motive := fun _ => ℕ) F n, fun n => ?_⟩
    beta_reduce
    rw [Nat.strongRec_eq, hF]
    have e : ∀ j < n, (fun j => if hj : j < n then
        (fun m (_ : m < n) => Nat.strongRec (motive := fun _ => ℕ) F m) j hj else 0) j =
          Nat.strongRec (motive := fun _ => ℕ) F j := by
      intro j hj; simp only [hj, dif_pos]
    have hiff := Pcongr e
    split_ifs with h0 h1 h2 h2
    · rfl
    · congr 1
      exact funext fun v => propext (hiff v)
    · exact absurd ((exists_congr hiff).1 h1) h2
    · exact absurd ((exists_congr hiff).2 h2) h1
    · rfl
  have Gge : ∀ n, 2 ≤ G n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [hG]
      split_ifs with h0 h1
      · exact le_refl 2
      · exact ((hP _ _ _).1 (Nat.find_spec h1)).1
      · exact absurd (Pex n G ih) h1
  refine ⟨fun r c => G (I r c), ?_, ?_⟩
  · show G (I 0 0) = 2
    rw [hG, hI]; simp
  intro r c hr hc
  have eligIff : ∀ v, Eligible (fun r c => G (I r c)) r c v ↔ P (I r c) G v := by
    intro v
    rw [hP]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · have key : ∃ s d, d ≤ s ∧ Earlier r c s d ∧ UpperOrSideNeighbor r c s d := by
          rcases Nat.lt_or_ge c r with h | h
          · exact ⟨r - 1, c, by omega, Or.inl (by omega), Or.inl ⟨by omega, Or.inl rfl⟩⟩
          · exact ⟨r - 1, r - 1, le_refl _, Or.inl (by omega),
              Or.inl ⟨by omega, Or.inr (by omega)⟩⟩
        obtain ⟨s, d, hd, he, hn⟩ := key
        have := h3 s d hd he hn
        rcases Nat.lt_or_ge v 2 with hv | hv
        · interval_cases v
          all_goals first | omega | (rw [Nat.gcd_one_left] at this; omega)
        · exact hv
      · intro s d hd hl
        exact h2 s d hd ((hlt hc hd).1 hl)
      · intro r' c' s d hc' hd hk hl hn
        obtain ⟨rfl, rfl⟩ := hinj hc hc' hk
        exact h3 s d hd ((hlt hc' hd).1 hl) hn
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by omega, ?_, ?_⟩
      · intro s d hd he
        exact h2 s d hd ((hlt hc hd).2 he)
      · intro s d hd he hn
        exact h3 r c s d hc hd rfl ((hlt hc hd).2 he) hn
  have hk : I r c ≠ 0 := by
    rw [hI]; have : 1 ≤ r * r := Nat.one_le_iff_ne_zero.2 (by positivity); omega
  have hex : ∃ v, P (I r c) G v := Pex _ G (fun j _ => Gge j)
  have hA : G (I r c) = Nat.find hex := by
    rw [hG, if_neg hk, dif_pos hex]
  constructor
  · show Eligible _ r c (G (I r c))
    rw [eligIff, hA]
    exact Nat.find_spec hex
  · intro v hv
    show G (I r c) ≤ v
    rw [hA]
    exact Nat.find_min' hex ((eligIff v).1 hv)

/-- Core: in the greedy triangle every prime divides the last cell of infinitely many rows
(the last cell of row `r` is `(r, r)` for odd `r` and `(r, 0)` for even `r`). -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, a 0 0 = 2 →
    (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c)) →
      ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ p ∣ a r (if r % 2 = 1 then r else 0)

/-- Row-start argument: if every prime divides infinitely many row ends of the greedy
triangle, then every number greater than one occurs in it. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, a 0 0 = 2 →
    (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c)) →
      (∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ p ∣ a r (if r % 2 = 1 then r else 0)) →
        ∀ v : ℕ, 1 < v → ∃ r c : ℕ, c ≤ r ∧ a r c = v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394409.main := by
  intro h1 h2
  obtain ⟨a, h0, hg⟩ := exists_greedy
  exact ⟨a, h0, hg, h2 a h0 hg (h1 a h0 hg)⟩

end OMA.R_oeis_a394409_R1
