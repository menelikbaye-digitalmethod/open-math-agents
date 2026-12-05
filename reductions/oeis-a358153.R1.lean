import OMAStatements.S_oeis_a358153
import Mathlib

-- Reduction oeis-a358153.R1 of A358153: Lexicographically earliest infinite sequence of distinct positive integers on a square spiral such that each number shares a facto
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
-- * exists_valid: a Valid sequence exists (so IsLexEarliest is not vacuous and does not force
--   the degenerate value 0). Construction (idea of note #525489): give every grid edge its own
--   prime and every index i a fresh prime; f i is that fresh prime times the four edge primes
--   of the cell pos i. Orthogonal cells share an edge prime, diagonal cells share no edge, and
--   the fresh prime makes f injective without needing injectivity of the spiral.
-- * valid_of_lex: a lexicographically earliest a is itself Valid: by induction every prefix of
--   a extends to a Valid sequence (Nat.sInf_mem on the nonempty set of admissible values), and
--   every condition in Valid involves only finitely many indices.
-- H1 (core, EKG-type, open): in a Valid lexicographically earliest a, every prime divides
--   infinitely many terms.
-- H2 (EKG step): in a Valid lexicographically earliest a, if every prime factor of a
--   non-prime-power m divides infinitely many terms, then m occurs.

open OMA.S_oeis_a358153

namespace OMA.R_oeis_a358153_R1

lemma pr_inj {a b : ℕ} : Nat.nth Nat.Prime a = Nat.nth Nat.Prime b ↔ a = b :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).eq_iff

lemma enc_inj {x y x' y' : ℤ} {b b' : Bool} :
    2 * Encodable.encode (x, y, b) = 2 * Encodable.encode (x', y', b') ↔
      x = x' ∧ y = y' ∧ b = b' := by
  constructor
  · intro h
    have h2 : Encodable.encode (x, y, b) = Encodable.encode (x', y', b') := by omega
    have := Encodable.encode_injective h2
    simpa using this
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- A Valid sequence exists. -/
theorem exists_valid : ∃ f : ℕ → ℕ, Valid f := by
  obtain ⟨ek, hE⟩ : ∃ ek : ℤ → ℤ → Bool → ℕ, ∀ x y b, ek x y b = 2 * Encodable.encode (x, y, b) :=
    ⟨_, fun _ _ _ => rfl⟩
  have ek_inj : ∀ {x y x' y' : ℤ} {b b' : Bool},
      ek x y b = ek x' y' b' ↔ x = x' ∧ y = y' ∧ b = b' := by
    intro x y x' y' b b'
    rw [hE, hE]; exact enc_inj
  obtain ⟨cellIdx, hC⟩ : ∃ cellIdx : ℕ → ℤ × ℤ → List ℕ, ∀ i c, cellIdx i c =
      [2 * i + 1, ek c.1 c.2 false, ek (c.1 - 1) c.2 false, ek c.1 c.2 true,
        ek c.1 (c.2 - 1) true] := ⟨_, fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, ∀ i, F i = ((cellIdx i (pos i)).map (Nat.nth Nat.Prime)).prod :=
    ⟨_, fun _ => rfl⟩
  have F_pos : ∀ i, 0 < F i := by
    intro i
    rw [hF]
    apply List.prod_pos
    intro a ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    exact (Nat.prime_nth_prime k).pos
  have pr_dvd_F : ∀ {i k : ℕ}, k ∈ cellIdx i (pos i) → Nat.nth Nat.Prime k ∣ F i := by
    intro i k h
    rw [hF]
    exact List.dvd_prod (List.mem_map_of_mem h)
  have prime_dvd_F : ∀ {p i : ℕ}, p.Prime → p ∣ F i →
      ∃ k ∈ cellIdx i (pos i), p = Nat.nth Nat.Prime k := by
    intro p i hp h
    rw [hF] at h
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).1 h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    exact ⟨k, hk, (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime k)).1 hpa⟩
  have orth_share : ∀ (i j : ℕ) (p q : ℤ × ℤ), Orth p q →
      ∃ k, k ∈ cellIdx i p ∧ k ∈ cellIdx j q := by
    intro i j p q h
    obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := q
    simp only [Orth] at h
    have hc : (x - x' = 1 ∧ y = y') ∨ (x - x' = -1 ∧ y = y') ∨
        (x = x' ∧ y - y' = 1) ∨ (x = x' ∧ y - y' = -1) := by omega
    rcases hc with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · obtain rfl : x' = x - 1 := by omega
      exact ⟨ek (x - 1) y false, by simp [hC], by simp [hC]⟩
    · obtain rfl : x' = x + 1 := by omega
      exact ⟨ek x y false, by simp [hC], by simp [hC]⟩
    · obtain rfl : y' = y - 1 := by omega
      exact ⟨ek x (y - 1) true, by simp [hC], by simp [hC]⟩
    · obtain rfl : y' = y + 1 := by omega
      exact ⟨ek x y true, by simp [hC], by simp [hC]⟩
  have diag_disj : ∀ (i j : ℕ) (p q : ℤ × ℤ), i ≠ j → Diag p q → ∀ k : ℕ,
      k ∈ cellIdx i p → k ∈ cellIdx j q → False := by
    intro i j p q hij h k h1 h2
    obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := q
    simp only [Diag] at h
    have hx : x - x' = 1 ∨ x - x' = -1 := by omega
    have hy : y - y' = 1 ∨ y - y' = -1 := by omega
    simp only [hC, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
      first
      | omega
      | (simp only [hE] at h2; omega)
      | (rw [ek_inj] at h2; simp at h2 <;> omega)
  refine ⟨F, F_pos, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : Nat.nth Nat.Prime (2 * i + 1) ∣ F j := hij ▸ pr_dvd_F (by simp [hC])
    obtain ⟨k, hk, hk'⟩ := prime_dvd_F (Nat.prime_nth_prime _) h1
    rw [pr_inj] at hk'
    subst hk'
    simp only [hC, List.mem_cons, List.not_mem_nil, or_false, hE] at hk
    omega
  · intro i j h
    obtain ⟨k, hk1, hk2⟩ := orth_share i j (pos i) (pos j) h
    have hd : Nat.nth Nat.Prime k ∣ Nat.gcd (F i) (F j) :=
      Nat.dvd_gcd (pr_dvd_F hk1) (pr_dvd_F hk2)
    have hg : 0 < Nat.gcd (F i) (F j) := Nat.gcd_pos_of_pos_left _ (F_pos i)
    exact lt_of_lt_of_le (Nat.prime_nth_prime k).one_lt (Nat.le_of_dvd hg hd)
  · intro i j h
    have hij : i ≠ j := by
      rintro rfl
      simp [Diag] at h
    by_contra hne
    obtain ⟨p, hp, hpi, hpj⟩ := (Nat.Prime.not_coprime_iff_dvd).1 hne
    obtain ⟨k, hk, rfl⟩ := prime_dvd_F hp hpi
    obtain ⟨k', hk', hkk⟩ := prime_dvd_F hp hpj
    rw [pr_inj] at hkk
    subst hkk
    exact diag_disj i j (pos i) (pos j) hij h k hk hk'

theorem prefix_ext (hex : ∃ f, Valid f) (a : ℕ → ℕ) (ha : IsLexEarliest a) :
    ∀ n, ∃ f, Valid f ∧ ∀ i < n, f i = a i := by
  intro n
  induction n with
  | zero => obtain ⟨f, hf⟩ := hex; exact ⟨f, hf, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨f, hf, hfa⟩ := ih
    have hne : {v : ℕ | ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}.Nonempty :=
      ⟨f n, f, hf, hfa, rfl⟩
    have hmem := Nat.sInf_mem hne
    rw [← ha n] at hmem
    obtain ⟨g, hg, hga, hgn⟩ := hmem
    refine ⟨g, hg, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact hga i h
    · exact hgn

theorem valid_of_lex (a : ℕ → ℕ) (ha : IsLexEarliest a) : Valid a := by
  have P := prefix_ext exists_valid a ha
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · obtain ⟨f, hf, hfa⟩ := P (i + 1)
    rw [← hfa i (by omega)]; exact hf.1 i
  · obtain ⟨f, hf, hfa⟩ := P (max i j + 1)
    apply hf.2.1
    rw [hfa i (by omega), hfa j (by omega)]; exact hij
  · obtain ⟨f, hf, hfa⟩ := P (max i j + 1)
    rw [← hfa i (by omega), ← hfa j (by omega)]; exact hf.2.2.1 i j h
  · obtain ⟨f, hf, hfa⟩ := P (max i j + 1)
    rw [← hfa i (by omega), ← hfa j (by omega)]; exact hf.2.2.2 i j h

/-- Core: in a Valid lexicographically earliest sequence every prime divides infinitely many
terms. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Valid a → IsLexEarliest a → ∀ p : ℕ, p.Prime → {n : ℕ | p ∣ a n}.Infinite

/-- EKG step: a non-prime-power all of whose prime factors divide infinitely many terms
occurs. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Valid a → IsLexEarliest a → ∀ m : ℕ, 1 < m → ¬ IsPrimePow m →
    (∀ p ∈ m.primeFactors, {n : ℕ | p ∣ a n}.Infinite) → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358153.main := by
  intro h1 h2 a ha m hm1 hm2
  have hv := valid_of_lex a ha
  exact h2 a hv ha m hm1 hm2 fun p hp => h1 a hv ha p (Nat.prime_of_mem_primeFactors hp)

end OMA.R_oeis_a358153_R1
