import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1

-- uses note #249618

/-!
# Constant-jump `32`-chains with mod-7 sieve vs `512`-ultra-jump count on the `31 mod 480` branch

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1.H1` (impossibility of arbitrarily long
stationary `31 mod 480` chains `f` in `S` with `32 ∣ 1 + f i`, `ordCompl[2] (1 + f i) = f (i + 1)`,
and `(1 + f i).factorization 2 % 4 = 1`) via unconditional chain geometry, mod-7 orbit sieving, and
disjoint-block pigeonhole (`H1`):

1. **Strict descent and injectivity**: `32 ∣ 1 + f i` forces `f (i + 1) < f i`, so `f` is strictly
   decreasing and injective on `{0, ..., L}`.
2. **Exact edge dichotomy (`32` vs `512`)**: from `32 ∣ 1 + f i` and
   `(1 + f i).factorization 2 % 4 = 1`, each edge either has exact constant multiplier
   `1 + f i = 32 * f (i + 1)` or is a `512`-ultra-jump (`512 ∣ 1 + f i`).
3. **Mod-7 orbit sieve on pure `32`-runs**: along any pure `32`-run `1 + h j = 32 * h (j + 1)` of
   length `A + 2` in primes exceeding `7`, lookahead of two steps eliminates residues `0, 2, 6`
   modulo `7`, locking `h j % 7 ∈ {1, 3, 4, 5}` for every `j ≤ A`.
4. **Disjoint-block pigeonhole**: on any chain of length `L = (K + 1) * (A + 3)`, partitioning into
   `K + 1` disjoint blocks of length `A + 2` either yields a pure `32`-chain of length `A` with
   locked mod-7 residues (`H2`) or produces `K + 1` distinct `512`-ultra-jump primes in `S`
   (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R1

open scoped BigOperators Classical

/-- Unconditional block extraction: any stationary `31 mod 480` chain of length
`(K + 1) * (A + 3)` either contains a pure `32`-chain of length `A` with mod-7 residues locked in
`{1, 3, 4, 5}` or forces at least `K + 1` distinct `512`-ultra-jump primes in `S`. -/
def H1 : Prop :=
  ∀ (A K : ℕ) (S : Finset ℕ) (f : ℕ → ℕ),
    let L := (K + 1) * (A + 3)
    (∀ p ∈ S, p.Prime) →
    (∀ i ≤ L, f i ∈ S) →
    (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
    (∀ i < L, f i % 480 = 31 ∧ f (i + 1) % 480 = 31 ∧ (1 + f i).factorization 2 % 4 = 1) →
    (∃ g : ℕ → ℕ, (∀ j ≤ A, g j ∈ S ∧ g j % 480 = 31 ∧
        (g j % 7 = 1 ∨ g j % 7 = 3 ∨ g j % 7 = 4 ∨ g j % 7 = 5)) ∧
      (∀ j < A, 1 + g j = 32 * g (j + 1))) ∨
    K + 1 ≤ (S.filter (fun q =>
      ordCompl[2] (1 + q) ∈ S ∧ q % 480 = 31 ∧ 512 ∣ 1 + q)).card

/-- Uniform length bound on pure constant-multiplier `1 + g j = 32 * g (j + 1)` chains in `S` with
`g j % 480 = 31` and `g j % 7 ∈ {1, 3, 4, 5}`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ g : ℕ → ℕ,
        (∀ j ≤ A, g j ∈ S ∧ g j % 480 = 31 ∧
          (g j % 7 = 1 ∨ g j % 7 = 3 ∨ g j % 7 = 4 ∨ g j % 7 = 5)) →
        (∀ j < A, 1 + g j = 32 * g (j + 1)) → False

/-- Uniform count bound on `512`-ultra-jump simple primes `q ∈ S` with `ordCompl[2] (1 + q) ∈ S`,
`q % 480 = 31`, and `512 ∣ 1 + q`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        ordCompl[2] (1 + q) ∈ S ∧ q % 480 = 31 ∧ 512 ∣ 1 + q)).card ≤ K

/-- Strict descent along any `32`-divisible odd-part chain. -/
lemma chain_strict_anti {L : ℕ} {f : ℕ → ℕ}
    (hpos : ∀ i ≤ L, 0 < f i)
    (hedges : ∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) :
    ∀ {i j : ℕ}, i < j → j ≤ L → f j < f i := by
  have hstep : ∀ k < L, f (k + 1) < f k := by
    intro k hk
    obtain ⟨h32, hord⟩ := hedges k hk
    have hv5 : 5 ≤ (1 + f k).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + f k ≠ 0)).mp h32
    have hpow : 32 ≤ 2 ^ (1 + f k).factorization 2 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hv5
    have hsplit : 2 ^ (1 + f k).factorization 2 * f (k + 1) = 1 + f k :=
      hord ▸ Nat.ordProj_mul_ordCompl_eq_self (1 + f k) 2
    have h32f : 32 * f (k + 1) ≤ 1 + f k :=
      hsplit ▸ Nat.mul_le_mul_right (f (k + 1)) hpow
    have hpos1 : 0 < f (k + 1) := hpos (k + 1) (by omega)
    omega
  intro i j hij hj
  induction j with
  | zero => omega
  | succ k ih =>
    rcases (by omega : i = k ∨ i < k) with rfl | hik
    · exact hstep i (by omega)
    · exact (hstep k (by omega)).trans (ih hik (by omega))

/-- Injectivity of `f` on `{0, ..., L}` from strict descent. -/
lemma chain_inj {L : ℕ} {f : ℕ → ℕ}
    (hpos : ∀ i ≤ L, 0 < f i)
    (hedges : ∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1))
    {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) (heq : f i = f j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (chain_strict_anti hpos hedges hlt hj).ne'
  · rfl
  · exact absurd heq (chain_strict_anti hpos hedges hgt hi).ne

/-- Each `1 mod 4` high-jump edge either has exact multiplier `32` or is divisible by `512`. -/
lemma edge_32_or_512 {q r : ℕ} (h32 : 32 ∣ 1 + q) (hord : ordCompl[2] (1 + q) = r)
    (hv4 : (1 + q).factorization 2 % 4 = 1) :
    1 + q = 32 * r ∨ 512 ∣ 1 + q := by
  let v := (1 + q).factorization 2
  have hv5 : 5 ≤ v :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + q ≠ 0)).mp h32
  have hsplit : 2 ^ v * r = 1 + q := hord ▸ Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rcases (by omega : v = 5 ∨ 9 ≤ v) with hv_eq | hv9
  · left
    rw [← hsplit, hv_eq]
    ring
  · right
    obtain ⟨m, hm⟩ : ∃ m, v = m + 9 := ⟨v - 9, by omega⟩
    refine ⟨2 ^ m * r, ?_⟩
    rw [← hsplit, hm, pow_add]
    ring

/-- Two-step mod-7 lookahead locks `h j % 7 ∈ {1, 3, 4, 5}` along pure `32`-runs of primes `> 7`. -/
lemma mod_seven_orbit_32 {A : ℕ} {h : ℕ → ℕ}
    (hprime : ∀ j ≤ A + 2, (h j).Prime)
    (hbig : ∀ j ≤ A + 2, 7 < h j)
    (hstep : ∀ j < A + 2, 1 + h j = 32 * h (j + 1)) :
    ∀ j ≤ A, h j % 7 = 1 ∨ h j % 7 = 3 ∨ h j % 7 = 4 ∨ h j % 7 = 5 := by
  have hn0 : ∀ t ≤ A + 2, h t % 7 ≠ 0 := by
    intro t ht h0
    have hd := Nat.dvd_iff_mod_eq_zero.mpr h0
    have eq := ((hprime t ht).dvd_iff_eq (by decide : 7 ≠ 1)).mp hd
    have := hbig t ht
    omega
  intro j hj
  have hz0 := hn0 j (by omega)
  have hz1 := hn0 (j + 1) (by omega)
  have hz2 := hn0 (j + 2) (by omega)
  have he1 : (1 + h j) % 7 = (4 * (h (j + 1) % 7)) % 7 := by
    have hm := congrArg (fun n : ℕ => n % 7) (hstep j (by omega))
    rw [Nat.mul_mod, show 32 % 7 = 4 by decide] at hm
    exact hm
  have he2 : (1 + h (j + 1)) % 7 = (4 * (h (j + 2) % 7)) % 7 := by
    have hm := congrArg (fun n : ℕ => n % 7) (hstep (j + 1) (by omega))
    rw [Nat.mul_mod, show 32 % 7 = 4 by decide] at hm
    exact hm
  omega

/-- Proof of `H1`: disjoint-block pigeonhole separating pure `32`-runs from `512`-ultra-jumps. -/
theorem stationary_chain_dichotomy : H1 := by
  intro A K S f L hp hmem hedges hres
  have hpos : ∀ i ≤ L, 0 < f i := fun i hi => (hp _ (hmem i hi)).pos
  have hidx_lt {b j : ℕ} (hb : b < K + 1) (hj : j ≤ A + 2) :
      b * (A + 3) + j < L := by
    have hmul : (b + 1) * (A + 3) ≤ (K + 1) * (A + 3) :=
      Nat.mul_le_mul_right (A + 3) hb
    dsimp [L]
    nlinarith
  by_cases hrun : ∃ b < K + 1, ∀ j < A + 2,
      1 + f (b * (A + 3) + j) = 32 * f (b * (A + 3) + j + 1)
  · left
    obtain ⟨b, hb, hstep⟩ := hrun
    let g (j : ℕ) := f (b * (A + 3) + j)
    have hg_step : ∀ j < A + 2, 1 + g j = 32 * g (j + 1) := by
      intro j hj
      dsimp [g]
      rw [show b * (A + 3) + (j + 1) = b * (A + 3) + j + 1 by omega]
      exact hstep j hj
    have hg_prime : ∀ j ≤ A + 2, (g j).Prime := fun j hj =>
      hp _ (hmem _ (hidx_lt hb hj).le)
    have hg_480 : ∀ j ≤ A + 2, g j % 480 = 31 := fun j hj =>
      (hres _ (hidx_lt hb hj)).1
    have hg_big : ∀ j ≤ A + 2, 7 < g j := by
      intro j hj
      have h31 := hg_480 j hj
      have := Nat.mod_le (g j) 480
      omega
    have hg_mod7 := mod_seven_orbit_32 hg_prime hg_big hg_step
    refine ⟨g, ?_, fun j hj => hg_step j (by omega)⟩
    intro j hj
    exact ⟨hmem _ (hidx_lt hb (by omega)).le, hg_480 j (by omega), hg_mod7 j hj⟩
  · right
    push Not at hrun
    let jb (b : ℕ) : ℕ := if hb : b < K + 1 then (hrun b hb).choose else 0
    have hjb (b : ℕ) (hb : b < K + 1) :
        jb b < A + 2 ∧ 1 + f (b * (A + 3) + jb b) ≠ 32 * f (b * (A + 3) + jb b + 1) := by
      simp only [jb, dif_pos hb]
      exact (hrun b hb).choose_spec
    let idx (b : ℕ) := b * (A + 3) + jb b
    let U := S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ q % 480 = 31 ∧ 512 ∣ 1 + q)
    have hmap : Set.MapsTo (fun b => f (idx b)) (Finset.range (K + 1) : Set ℕ) (U : Set ℕ) := by
      intro b hbR
      have hb : b < K + 1 := Finset.mem_range.mp hbR
      obtain ⟨hj_lt, hj_ne⟩ := hjb b hb
      have hi_lt : idx b < L := hidx_lt hb (by omega)
      obtain ⟨h32, hord⟩ := hedges (idx b) hi_lt
      obtain ⟨h480, _, hv4⟩ := hres (idx b) hi_lt
      have h512 : 512 ∣ 1 + f (idx b) := by
        rcases edge_32_or_512 h32 hord hv4 with h32_eq | h512_dvd
        · exact absurd (by simpa [idx, add_assoc] using h32_eq) hj_ne
        · exact h512_dvd
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem _ hi_lt.le, ?_, h480, h512⟩)
      rw [hord]
      exact hmem (idx b + 1) hi_lt
    have hinj : Set.InjOn (fun b => f (idx b)) (Finset.range (K + 1) : Set ℕ) := by
      intro b1 hb1R b2 hb2R heq
      have hb1 : b1 < K + 1 := Finset.mem_range.mp hb1R
      have hb2 : b2 < K + 1 := Finset.mem_range.mp hb2R
      have hj1 : jb b1 < A + 2 := (hjb b1 hb1).1
      have hj2 : jb b2 < A + 2 := (hjb b2 hb2).1
      have hi1 : idx b1 ≤ L := (hidx_lt hb1 (by omega)).le
      have hi2 : idx b2 ≤ L := (hidx_lt hb2 (by omega)).le
      have hidx_eq : idx b1 = idx b2 := chain_inj hpos hedges hi1 hi2 heq
      dsimp [idx] at hidx_eq
      rcases lt_trichotomy b1 b2 with hlt | rfl | hgt
      · exfalso
        have hm : (b1 + 1) * (A + 3) ≤ b2 * (A + 3) := Nat.mul_le_mul_right (A + 3) hlt
        nlinarith
      · rfl
      · exfalso
        have hm : (b2 + 1) * (A + 3) ≤ b1 * (A + 3) := Nat.mul_le_mul_right (A + 3) hgt
        nlinarith
    have hcard := Finset.card_le_card_of_injOn (fun b => f (idx b)) hmap hinj
    simpa [U] using hcard

/-- Combining `H1`, `H2`, and `H3` yields `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1.H1`. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨A, hA⟩ := h2 c hc hpow
  obtain ⟨K, hK⟩ := h3 c hc hpow
  refine ⟨(K + 1) * (A + 3), ?_⟩
  intro a S b u ha hcard hsub hp hbal f hmem hedges hres
  rcases h1 A K S f (fun p hpS => (hp p hpS).1) hmem hedges hres with
      ⟨g, hg_mem, hg_step⟩ | hultra
  · exact hA a S ha hcard hsub hp hbal g hg_mem hg_step
  · have hcap := hK a S ha hcard hsub hp hbal
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R1
