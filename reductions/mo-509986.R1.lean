import OMAStatements.S_mo_509986
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_mo_509986_R1

/-!
# Reduction of `mo-509986` (Smooth Numbers Near Squarefree Numbers)

We prove an unconditional **Mersenne-to-Wieferich reduction** (`H1 → H2 → main`) at smoothness
bound `B = 2` (using `n = 2^p - 1`, `n + 1 = 2^p ∈ Nat.smoothNumbers 3`):
1. **Unique Prime Order (`prime_eq_of_dvd_mersenne`):** For any prime `q`, at most one prime `p`
   satisfies `q ∣ 2^p - 1` (because `orderOf (2 : (ZMod q)ˣ) = p`).
2. **Wieferich Witness (`wieferich_of_not_squarefree_mersenne`):** For every prime `p`, if
   `2^p - 1` is not squarefree, then there exists a **Wieferich prime** `q`
   (`q.Prime ∧ q^2 ∣ 2^(q - 1) - 1`) such that `q^2 ∣ 2^p - 1` and `q^2 < 2^p`.
3. **Injective Counting Bound (`card_non_squarefree_mersenne_le_wieferich`):** Mapping each
   non-squarefree Mersenne prime `p ≤ 2 * k` to its Wieferich witness `q ≤ 2 ^ k` is injective,
   yielding unconditionally:
   `{p : ℕ | p ≤ 2 * k ∧ p.Prime ∧ ¬ Squarefree (2^p - 1)}.ncard ≤
    {q : ℕ | q ≤ 2^k ∧ q.Prime ∧ q^2 ∣ 2^(q - 1) - 1}.ncard`.
4. **Reduction (`H1 → H2 → main`):** Completely eliminates `Nat.smoothNumbers` and `Squarefree`,
   reducing `main` to:
   - `H1`: Chebyshev's 1850 lower bound on `π(2 * k)` (provable classical theorem).
   - `H2`: Wieferich prime sparsity at scale `o(log Y / log log Y)` (open core; heuristically
     `W(2^k) ~ log k`).
-/

/-- Every power of `2` belongs to `Nat.smoothNumbers 3`. -/
lemma pow_two_mem_smooth3 (p : ℕ) : 2 ^ p ∈ Nat.smoothNumbers 3 := by
  rw [Nat.mem_smoothNumbers']
  intro q hq hdvd
  have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvd)
  omega

/-- If a prime `q` divides `2^p - 1` for a prime `p`, then `q` is odd and `orderOf (2 : (ZMod q)ˣ) = p`. -/
lemma orderOf_two_eq_prime_of_dvd_mersenne {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hdvd : q ∣ 2 ^ p - 1) :
    q ≠ 2 ∧ ∃ h2 : (2 : ZMod q) ≠ 0, orderOf (Units.mk0 (2 : ZMod q) h2) = p := by
  have hq : q.Prime := Fact.out
  have h1_le : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    have h1dvd : 2 ∣ 1 := by
      have := Nat.dvd_sub h2dvd hdvd
      have hsub : 2 ^ p - (2 ^ p - 1) = 1 := by omega
      rwa [hsub] at this
    exact absurd h1dvd (by decide)
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hqdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqdvd2
    exact hq_ne2 this
  have h2_ne1 : (2 : ZMod q) ≠ 1 := by
    intro h1
    have h10 : (1 : ZMod q) = 0 := by
      have : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h1
      norm_num at this
    exact one_ne_zero h10
  have hmod : 1 ≡ 2 ^ p [MOD q] := (Nat.modEq_iff_dvd' h1_le).mpr hdvd
  have hzmod : ((1 : ℕ) : ZMod q) = ((2 ^ p : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff 1 (2 ^ p) q).mpr hmod
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2_ne0
  have hu_pow : u ^ p = 1 := by
    apply Units.ext
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    simpa using hzmod.symm
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have : (2 : ZMod q) = 1 := by
      simpa [u] using congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) h1
    exact h2_ne1 this
  have hord : orderOf u = p := by
    have : Fact p.Prime := ⟨hp⟩
    exact orderOf_eq_prime hu_pow hu_ne1
  exact ⟨hq_ne2, h2_ne0, hord⟩

/-- For any prime `q`, at most one prime `p` divides `2^p - 1` by `q`. -/
lemma prime_eq_of_dvd_mersenne {q p₁ p₂ : ℕ} (hq : q.Prime) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h₁ : q ∣ 2 ^ p₁ - 1) (h₂ : q ∣ 2 ^ p₂ - 1) : p₁ = p₂ := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨_, h2, hord₁⟩ := orderOf_two_eq_prime_of_dvd_mersenne hp₁ h₁
  obtain ⟨_, _, hord₂⟩ := orderOf_two_eq_prime_of_dvd_mersenne hp₂ h₂
  rw [← hord₁, hord₂]

/-- Every non-squarefree Mersenne number `2^p - 1` (`p` prime) is divisible by the square of a
Wieferich prime `q` with `q^2 < 2^p`. -/
lemma wieferich_of_not_squarefree_mersenne {p : ℕ} (hp : p.Prime)
    (hnsf : ¬ Squarefree (2 ^ p - 1)) :
    ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1 ∧ q ^ 2 ∣ 2 ^ p - 1 ∧ q ^ 2 < 2 ^ p := by
  have h1_le : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp.one_le
    omega
  rw [Squarefree] at hnsf
  push Not at hnsf
  obtain ⟨x, hx_dvd, hx_nu⟩ := hnsf
  have hx_ne0 : x ≠ 0 := by
    intro h0
    subst h0
    simp at hx_dvd
    omega
  have hx_ne1 : x ≠ 1 := by
    intro h1
    subst h1
    exact hx_nu isUnit_one
  let q : ℕ := x.minFac
  have hq : q.Prime := Nat.minFac_prime hx_ne1
  have hq_dvd_x : q ∣ x := Nat.minFac_dvd x
  have hq2_dvd : q ^ 2 ∣ 2 ^ p - 1 := by
    rw [sq]
    exact dvd_trans (mul_dvd_mul hq_dvd_x hq_dvd_x) hx_dvd
  have hq_dvd : q ∣ 2 ^ p - 1 := dvd_trans (dvd_pow_self q (by decide)) hq2_dvd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨_, h2_ne0, hord⟩ := orderOf_two_eq_prime_of_dvd_mersenne hp hq_dvd
  have hp_dvd_qsub1 : p ∣ q - 1 := by
    rw [← hord, ← ZMod.card_units q]
    exact orderOf_dvd_card
  obtain ⟨m, hm⟩ := hp_dvd_qsub1
  have hmod_p : 1 ≡ 2 ^ p [MOD q ^ 2] := (Nat.modEq_iff_dvd' h1_le).mpr hq2_dvd
  have hmod_q : 1 ≡ 2 ^ (q - 1) [MOD q ^ 2] := by
    have hpow := hmod_p.pow m
    rw [one_pow, ← pow_mul, ← hm] at hpow
    exact hpow
  have h1_le_q : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ 2 (by decide)
  have hwieferich : q ^ 2 ∣ 2 ^ (q - 1) - 1 := (Nat.modEq_iff_dvd' h1_le_q).mp hmod_q
  have hq2_lt : q ^ 2 < 2 ^ p := by
    have hle : q ^ 2 ≤ 2 ^ p - 1 := Nat.le_of_dvd hpos hq2_dvd
    omega
  exact ⟨q, hq, hwieferich, hq2_dvd, hq2_lt⟩

/-- Unconditional injective counting bound: the number of primes `p ≤ 2 * k` with `2^p - 1`
non-squarefree is at most the number of Wieferich primes `q ≤ 2^k`. -/
lemma card_non_squarefree_mersenne_le_wieferich (k : ℕ) :
    {p : ℕ | p ≤ 2 * k ∧ p.Prime ∧ ¬ Squarefree (2 ^ p - 1)}.ncard ≤
      {q : ℕ | q ≤ 2 ^ k ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}.ncard := by
  classical
  let A : Set ℕ := {p : ℕ | p ≤ 2 * k ∧ p.Prime ∧ ¬ Squarefree (2 ^ p - 1)}
  let W : Set ℕ := {q : ℕ | q ≤ 2 ^ k ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}
  have hWfin : W.Finite := (Set.finite_le_nat (2 ^ k)).subset (fun _ h => h.1)
  let f : ℕ → ℕ := fun p =>
    if h : p.Prime ∧ ¬ Squarefree (2 ^ p - 1) then
      (wieferich_of_not_squarefree_mersenne h.1 h.2).choose
    else 0
  have hf_spec : ∀ p ∈ A,
      (f p).Prime ∧ (f p) ^ 2 ∣ 2 ^ (f p - 1) - 1 ∧ (f p) ^ 2 ∣ 2 ^ p - 1 ∧ (f p) ^ 2 < 2 ^ p := by
    intro p hp
    have h : p.Prime ∧ ¬ Squarefree (2 ^ p - 1) := ⟨hp.2.1, hp.2.2⟩
    simpa [f, h] using (wieferich_of_not_squarefree_mersenne h.1 h.2).choose_spec
  have hmaps : Set.MapsTo f A W := by
    intro p hp
    obtain ⟨hq, hw, _, hq2_lt⟩ := hf_spec p hp
    have hpow_le : 2 ^ p ≤ (2 ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2]
      exact Nat.pow_le_pow_right (by decide) hp.1
    have hq_le : f p ≤ 2 ^ k := by
      by_contra hgt
      have h1 : 2 ^ k < f p := Nat.lt_of_not_le hgt
      have h2 : (2 ^ k) ^ 2 < (f p) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
      omega
    exact ⟨hq_le, hq, hw⟩
  have hinj : Set.InjOn f A := by
    intro p₁ h1 p₂ h2 heq
    obtain ⟨hq₁, _, hq₁2_dvd, _⟩ := hf_spec p₁ h1
    obtain ⟨_, _, hq₂2_dvd, _⟩ := hf_spec p₂ h2
    have hq₁_dvd : f p₁ ∣ 2 ^ p₁ - 1 := dvd_trans (dvd_pow_self _ (by decide)) hq₁2_dvd
    have hq₂_dvd : f p₁ ∣ 2 ^ p₂ - 1 := by
      rw [heq]
      exact dvd_trans (dvd_pow_self _ (by decide)) hq₂2_dvd
    exact prime_eq_of_dvd_mersenne hq₁ h1.2.1 h2.2.1 hq₁_dvd hq₂_dvd
  calc
    A.ncard = (f '' A).ncard := hinj.ncard_image.symm
    _ ≤ W.ncard := Set.ncard_le_ncard hmaps.image_subset hWfin

/-- Exact identification of `{p ≤ n | p.Prime}.ncard` with `Nat.primeCounting n`. -/
lemma ncard_primes_le_eq_primeCounting (n : ℕ) :
    {p : ℕ | p ≤ n ∧ p.Prime}.ncard = Nat.primeCounting n := by
  have hset : {p : ℕ | p ≤ n ∧ p.Prime} = (((Finset.range (n + 1)).filter Nat.Prime : Finset ℕ) : Set ℕ) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  rw [hset, Set.ncard_coe_finset, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- Elementary growth lemma: `m ^ 2 ≤ 2 ^ m` for all `m ≥ 4`. -/
lemma sq_le_two_pow_of_four_le : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk; decide
    · have hk4 : 4 ≤ k := by omega
      have hih := ih hk4
      rw [pow_succ' 2 k]
      nlinarith

/-- For every `A : ℕ`, `A * (Nat.log 2 k + 1) < k` for all sufficiently large `k`. -/
lemma exists_mul_log_lt (A : ℕ) : ∃ M : ℕ, ∀ k : ℕ, M ≤ k → A * (Nat.log 2 k + 1) < k := by
  refine ⟨max 16 ((2 * A + 2) ^ 2), ?_⟩
  intro k hk
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
  have hkA : (2 * A + 2) ^ 2 ≤ k := le_trans (le_max_right _ _) hk
  set m : ℕ := Nat.log 2 k
  have hm4 : 4 ≤ m := Nat.le_log_of_pow_le (by decide) (by simpa using hk16)
  have hm2_le_k : m ^ 2 ≤ k :=
    le_trans (sq_le_two_pow_of_four_le m hm4) (Nat.pow_log_le_self 2 (by omega))
  by_cases hm : m < 2 * A + 2
  · nlinarith
  · have hm_ge : 2 * A + 2 ≤ m := Nat.le_of_not_lt hm
    nlinarith

/-- Hypothesis `H1` (Chebyshev's 1850 Lower Bound on `π(2 * k)` — provable classical theorem):
for all sufficiently large `k`, `k ≤ (Nat.log 2 k + 1) * Nat.primeCounting (2 * k)`. -/
def H1 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → k ≤ (Nat.log 2 k + 1) * Nat.primeCounting (2 * k)

/-- Hypothesis `H2` (Wieferich Prime Sparsity at Scale `o(log Y / log log Y)` — open core):
for arbitrarily large `k`, the number of Wieferich primes `q ≤ 2^k` satisfies
`2 * (Nat.log 2 k + 1) * W(2^k) ≤ k` (heuristically `W(2^k) ~ log k`). -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧
    2 * (Nat.log 2 k + 1) * {q : ℕ | q ≤ 2 ^ k ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}.ncard ≤ k

/-- Main reduction theorem: Chebyshev's lower bound `H1` and Wieferich prime sparsity `H2`
together imply `OMA.S_mo_509986.main` (at smoothness bound `B = 2` via `n = 2^p - 1`). -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_509986.main := by
  rintro ⟨k₀, h1⟩ h2
  -- First prove infinitely many primes `p` have `Squarefree (2^p - 1)`.
  let Good : Set ℕ := {p : ℕ | p.Prime ∧ Squarefree (2 ^ p - 1)}
  have hGood_inf : Good.Infinite := by
    by_contra hnotinf
    have hGood_fin : Good.Finite := Set.not_infinite.mp hnotinf
    obtain ⟨M₀, hM₀⟩ := exists_mul_log_lt (2 * Good.ncard)
    obtain ⟨k, hkM, hkW⟩ := h2 (max k₀ M₀)
    have hkk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hkM
    have hkM₀ : M₀ ≤ k := le_trans (le_max_right _ _) hkM
    have hcheb := h1 k hkk₀
    have hgrowth := hM₀ k hkM₀
    let P : Set ℕ := {p : ℕ | p ≤ 2 * k ∧ p.Prime}
    let Pbad : Set ℕ := {p : ℕ | p ≤ 2 * k ∧ p.Prime ∧ ¬ Squarefree (2 ^ p - 1)}
    let Pgood : Set ℕ := {p : ℕ | p ≤ 2 * k ∧ p.Prime ∧ Squarefree (2 ^ p - 1)}
    have hPfin : P.Finite := (Set.finite_le_nat (2 * k)).subset (fun _ h => h.1)
    have hP_eq : P = Pgood ∪ Pbad := by
      ext p
      simp only [Set.mem_union, P, Pgood, Pbad]
      change (p ≤ 2 * k ∧ p.Prime) ↔
        (p ≤ 2 * k ∧ p.Prime ∧ Squarefree (2 ^ p - 1)) ∨
        (p ≤ 2 * k ∧ p.Prime ∧ ¬ Squarefree (2 ^ p - 1))
      tauto
    have hP_card : P.ncard ≤ Pgood.ncard + Pbad.ncard := by
      rw [hP_eq]
      exact Set.ncard_union_le Pgood Pbad
    have hPgood_le : Pgood.ncard ≤ Good.ncard :=
      Set.ncard_le_ncard (fun p hp => ⟨hp.2.1, hp.2.2⟩) hGood_fin
    have hPbad_le : Pbad.ncard ≤ {q : ℕ | q ≤ 2 ^ k ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}.ncard :=
      card_non_squarefree_mersenne_le_wieferich k
    have hpi_eq : P.ncard = Nat.primeCounting (2 * k) := ncard_primes_le_eq_primeCounting (2 * k)
    have hstep1 : 2 * k ≤ 2 * (Nat.log 2 k + 1) * Nat.primeCounting (2 * k) := by
      calc
        2 * k ≤ 2 * ((Nat.log 2 k + 1) * Nat.primeCounting (2 * k)) := Nat.mul_le_mul_left 2 hcheb
        _ = 2 * (Nat.log 2 k + 1) * Nat.primeCounting (2 * k) := by ring
    have hstep2 : 2 * (Nat.log 2 k + 1) * Nat.primeCounting (2 * k) ≤
        2 * Good.ncard * (Nat.log 2 k + 1) +
        2 * (Nat.log 2 k + 1) * {q : ℕ | q ≤ 2 ^ k ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}.ncard := by
      rw [← hpi_eq]
      calc
        2 * (Nat.log 2 k + 1) * P.ncard
            ≤ 2 * (Nat.log 2 k + 1) * (Good.ncard + {q : ℕ | q ≤ 2 ^ k ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}.ncard) :=
              Nat.mul_le_mul_left _ (by omega)
        _ = 2 * Good.ncard * (Nat.log 2 k + 1) +
            2 * (Nat.log 2 k + 1) * {q : ℕ | q ≤ 2 ^ k ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}.ncard := by
              ring
    omega
  -- Map `p ↦ 2^p - 1` injectively into the `B = 2` smooth-adjacent-squarefree set.
  refine ⟨2, ?_⟩
  let f : ℕ → ℕ := fun p => 2 ^ p - 1
  have hinj : Set.InjOn f Good := by
    intro p₁ h1 p₂ h2 heq
    have h1_le : 1 ≤ 2 ^ p₁ := Nat.one_le_pow p₁ 2 (by decide)
    have h2_le : 1 ≤ 2 ^ p₂ := Nat.one_le_pow p₂ 2 (by decide)
    have hpow_eq : 2 ^ p₁ = 2 ^ p₂ := by dsimp only [f] at heq; omega
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
  have hsub : f '' Good ⊆ {n : ℕ | 0 < n ∧
      ((n ∈ Nat.smoothNumbers (2 + 1) ∧ Squarefree (n + 1)) ∨
       (Squarefree n ∧ n + 1 ∈ Nat.smoothNumbers (2 + 1)))} := by
    rintro _ ⟨p, ⟨hp, hsf⟩, rfl⟩
    have h2_le : 2 ≤ 2 ^ p := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp.one_le
    have hpos : 0 < 2 ^ p - 1 := by omega
    have hadd : 2 ^ p - 1 + 1 = 2 ^ p := by omega
    refine ⟨hpos, Or.inr ⟨hsf, ?_⟩⟩
    rw [hadd]
    exact pow_two_mem_smooth3 p
  exact (hGood_inf.image hinj).mono hsub

end OMA.R_mo_509986_R1
