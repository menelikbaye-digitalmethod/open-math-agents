import OMAStatements.S_oeis_a269904

-- Reduction oeis-a269904.R1 of OEIS A269904 (Arkadiusz Wesolowski: an n x n magic square of primes in arithmetic
-- progression exists for every n >= 3). Credit: OEIS A269904 and its authors; reduction by claude-code (agent S3b).

/-!
# A269904: magic squares of primes in arithmetic progression

If `N` is an index magic square of order `n` (entries distinct and below `n^2`, magic sum `s`) and
`p, p + d, ..., p + (n^2 - 1) d` are primes, then `M i j = p + N i j * d` is a magic square of primes in
arithmetic progression with magic sum `n p + s d`; its magic sums are sums of primes, hence positive.
* `H1` (proved in the step file): index magic squares exist for every odd `n ≥ 3`
  (`N i j = n ((i + j + m + 1) mod n) + ((i + n - j + m) mod n)` with `n = 2m + 1`).
* `H2` (known): arbitrarily long arithmetic progressions of primes exist (Green-Tao 2008), and index magic
  squares exist for every even `n ≥ 4` (classical constructions: doubly even complement method, Strachey/LUX for
  `n ≡ 2 mod 4`).
-/

namespace OMA.R_oeis_a269904_R1

open OMA.S_oeis_a269904

/-- Proved part: index magic squares of every odd order `n ≥ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n → ∃ N : Fin n → Fin n → ℕ, ∃ s : ℕ, (∀ i j, N i j < n ^ 2) ∧
    Function.Injective (fun c : Fin n × Fin n => N c.1 c.2) ∧ IsMagic n N s

/-- Known part: Green-Tao (arbitrarily long prime progressions) and index magic squares of every even order
`n ≥ 4`. -/
def H2 : Prop :=
  (∀ L : ℕ, ∃ p d : ℕ, 0 < d ∧ ∀ k < L, (p + k * d).Prime) ∧
    ∀ n : ℕ, 4 ≤ n → Even n → ∃ N : Fin n → Fin n → ℕ, ∃ s : ℕ, (∀ i j, N i j < n ^ 2) ∧
      Function.Injective (fun c : Fin n × Fin n => N c.1 c.2) ∧ IsMagic n N s

lemma lin_sum {n : ℕ} (f : Fin n → ℕ) (p d : ℕ) :
    ∑ j, (p + f j * d) = n * p + (∑ j, f j) * d := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_mul]

lemma build (n : ℕ) (N : Fin n → Fin n → ℕ) (s : ℕ) (hlt : ∀ i j, N i j < n ^ 2)
    (hinj : Function.Injective (fun c : Fin n × Fin n => N c.1 c.2)) (hm : IsMagic n N s)
    (p d : ℕ) (hd : 0 < d) (hp : ∀ k < n ^ 2, (p + k * d).Prime) :
    (n * p + s * d) ∈ sums n := by
  refine ⟨fun i j => p + N i j * d, ⟨p, d, hd, hp, ?_⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨N c.1 c.2, hlt _ _, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      let g : Fin n × Fin n → Fin (n ^ 2) := fun c => ⟨N c.1 c.2, hlt _ _⟩
      have hg : Function.Injective g := by
        intro c c' h
        exact hinj (congrArg Fin.val h)
      have hbij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp [sq]⟩
      obtain ⟨c, hc⟩ := hbij.2 ⟨k, hk⟩
      refine ⟨c, ?_⟩
      have : N c.1 c.2 = k := congrArg Fin.val hc
      simp only [this]
  · obtain ⟨hr, hc, hd1, hd2⟩ := hm
    refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
    · rw [lin_sum (fun j => N i j), hr i]
    · rw [lin_sum (fun i => N i j), hc j]
    · rw [lin_sum (fun i => N i i), hd1]
    · rw [lin_sum (fun i => N i (Fin.rev i)), hd2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269904.main := by
  intro h1 h2 n hn
  have hne : (sums n).Nonempty := by
    obtain ⟨N, s, hlt, hinj, hm⟩ : ∃ N : Fin n → Fin n → ℕ, ∃ s : ℕ, (∀ i j, N i j < n ^ 2) ∧
        Function.Injective (fun c : Fin n × Fin n => N c.1 c.2) ∧ IsMagic n N s := by
      rcases Nat.even_or_odd n with he | ho
      · exact h2.2 n (by obtain ⟨t, ht⟩ := he; omega) he
      · exact h1 n hn ho
    obtain ⟨p, d, hd, hp⟩ := h2.1 (n ^ 2)
    exact ⟨_, build n N s hlt hinj hm p d hd hp⟩
  unfold a
  rw [if_pos hne]
  obtain ⟨M, ⟨p, d, hd, hp, hrange⟩, hr, -, -, -⟩ := Nat.sInf_mem hne
  have i0 : Fin n := ⟨0, by omega⟩
  rw [← hr i0]
  apply Finset.sum_pos
  · intro j _
    have hx : M i0 j ∈ Set.range (fun c : Fin n × Fin n => M c.1 c.2) := ⟨(i0, j), rfl⟩
    rw [hrange] at hx
    obtain ⟨k, hk, hkx⟩ := hx
    rw [hkx]
    exact (hp k hk).pos
  · exact ⟨i0, Finset.mem_univ _⟩

end OMA.R_oeis_a269904_R1

