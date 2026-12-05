import OMAStatements.S_oeis_a257339
import Mathlib

-- Reduction oeis-a257339.R1 of A257339: Arrange numbers in a single clockwise spiral so that each number is relatively prime to its eight neighbors.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: the greedy spiral exists (a prime larger than the sum of all earlier values is
-- always eligible, so the least eligible value exists; built by strong recursion), with
-- a 0 = 1 and the IsLeast condition; 1 = a 0 occurs, and every v >= 2 is a prime power or has
-- at least two distinct prime factors.
-- H1 (core, open): in any greedy spiral every m with at least two distinct prime factors occurs.
-- H2 (prime powers): in any greedy spiral every prime power q^e (e >= 1) occurs. Proof (done,
--   to be submitted as R1.H2): if q^e never occurs, it is eligible at only finitely many cells
--   (there a(n) < q^e, and a is injective); if a multiple v of q is placed at a cell, all filled
--   neighbours are coprime to v hence to q^e, so q^e was eligible there; hence all multiples of
--   q sit in cells < N. The explicit spiral index idx(position n) = n with
--   idx(x, y) <= (2 max(|x|,|y|) + 1)^2 gives cells far out with no neighbour among cells < N,
--   where q^e is eligible: contradiction.
-- Why H1 is the hard part: for m = q1^a q2^b ... a cell can be blocked by multiples of q1 at
-- some neighbours and of q2 at others, and no density argument rules this out (note #650890).

open OMA.S_oeis_a257339

namespace OMA.R_oeis_a257339_R1

/-- The greedy spiral exists. -/
theorem exists_greedy : ∃ a : ℕ → ℕ, a 0 = 1 ∧
    ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : ℕ → (ℕ → ℕ) → ℕ → Prop, ∀ k g v, P k g v ↔
      (0 < v ∧ (∀ j < k, g j ≠ v) ∧
        ∀ j < k, Adjacent (position j) (position k) → Nat.Coprime v (g j)) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have Pcongr : ∀ {k : ℕ} {g h : ℕ → ℕ}, (∀ j < k, g j = h j) → ∀ v, P k g v ↔ P k h v := by
    intro k g h e v
    rw [hP, hP]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun j hj => by rw [← e j hj]; exact h2 j hj,
        fun j hj ha => by rw [← e j hj]; exact h3 j hj ha⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun j hj => by rw [e j hj]; exact h2 j hj,
        fun j hj ha => by rw [e j hj]; exact h3 j hj ha⟩
  have Pex : ∀ (k : ℕ) (g : ℕ → ℕ), (∀ j < k, 0 < g j) → ∃ v, P k g v := by
    intro k g hg
    set S := ∑ j ∈ Finset.range k, g j
    have hle : ∀ j < k, g j ≤ S := fun j hj =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (S + 1)
    refine ⟨p, (hP _ _ _).2 ⟨hp2.pos, fun j hj he => ?_, fun j hj _ => ?_⟩⟩
    · have := hle j hj; omega
    · rw [Nat.Prime.coprime_iff_not_dvd hp2]
      intro hd
      have h1 := Nat.le_of_dvd (hg j hj) hd
      have := hle j hj
      omega
  obtain ⟨F, hF⟩ : ∃ F : (n : ℕ) → ((m : ℕ) → m < n → ℕ) → ℕ, ∀ n ih, F n ih =
      if n = 0 then 1 else
        if h : ∃ v, P n (fun j => if hj : j < n then ih j hj else 0) v then Nat.find h
        else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ n, G n = if n = 0 then 1 else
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
  have Gpos : ∀ n, 0 < G n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [hG]
      split_ifs with h0 h1
      · exact Nat.one_pos
      · exact ((hP _ _ _).1 (Nat.find_spec h1)).1
      · exact absurd (Pex n G ih) h1
  refine ⟨G, by rw [hG]; simp, fun n hn => ?_⟩
  have eq : ∀ v, Eligible G n v ↔ P n G v := fun v => (hP n G v).symm
  have hex : ∃ v, P n G v := Pex n G (fun j _ => Gpos j)
  have hGn : G n = Nat.find hex := by
    rw [hG, if_neg (by omega), dif_pos hex]
  refine ⟨?_, fun v hv => ?_⟩
  · show Eligible G n (G n)
    rw [eq, hGn]; exact Nat.find_spec hex
  · rw [hGn]; exact Nat.find_min' hex ((eq v).1 hv)

/-- Core: in every greedy spiral, every number with at least two distinct prime factors occurs. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ m : ℕ, 2 ≤ m.primeFactors.card → ∃ n : ℕ, a n = m

/-- In every greedy spiral, every prime power occurs. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ q e : ℕ, q.Prime → 0 < e → ∃ n : ℕ, a n = q ^ e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257339.main := by
  intro h1 h2
  obtain ⟨a, ha0, hg⟩ := exists_greedy
  refine ⟨a, ha0, hg, fun v hv => ?_⟩
  rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | hv2
  · exact ⟨0, ha0⟩
  by_cases hc : 2 ≤ v.primeFactors.card
  · exact h1 a ha0 hg v hc
  have hne : v.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  have hpos := Finset.card_pos.2 hne
  have h1c : v.primeFactors.card = 1 := by omega
  obtain ⟨p, k, hp, hk, rfl⟩ :=
    (isPrimePow_nat_iff v).1 (isPrimePow_iff_card_primeFactors_eq_one.2 h1c)
  exact h2 a ha0 hg p k hp hk

end OMA.R_oeis_a257339_R1
