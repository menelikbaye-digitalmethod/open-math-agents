import OMAStatements.S_oeis_a214926

-- Reduction oeis-a214926.R1 of A214926: Difference A214925(n) - A214924(n), prime count between Ramanujan primes bounding maximal gap primes.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a214926_R1

open OMA.S_oeis_a214926

-- The prime count of the upper half interval tends to infinity.
def H1 : Prop :=
  ∀ k : ℕ, ∃ a : ℕ, ∀ x : ℕ, a ≤ x →
    k ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)

-- Half of every record gap contains a prime, allowing the upper rounding endpoint.
def H2 : Prop :=
  ∀ p : ℕ, IsRecordGap p → ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ 2 * r ≤ nextPrime p + 1

lemma ramanujan_threshold (growth : H1) (k : ℕ) :
    ∀ x : ℕ, ramanujan k ≤ x → k ≤ Nat.primeCounting x - Nat.primeCounting (x / 2) := by
  let S : Set ℕ := {a : ℕ | ∀ x : ℕ, a ≤ x → k ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}
  change sInf S ∈ S
  exact Nat.sInf_mem (growth k)

lemma predecessor_below (growth : H1) (k : ℕ) (hr : 0 < ramanujan k) :
    Nat.primeCounting (ramanujan k - 1) - Nat.primeCounting ((ramanujan k - 1) / 2) < k := by
  let r := ramanujan k
  change Nat.primeCounting (r - 1) - Nat.primeCounting ((r - 1) / 2) < k
  by_contra! hpred
  have hmem : r - 1 ∈ {a : ℕ | ∀ x : ℕ, a ≤ x →
      k ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)} := by
    intro x hx
    by_cases hxr : r ≤ x
    · exact ramanujan_threshold growth k x hxr
    · have heq : x = r - 1 := by omega
      simpa only [heq] using hpred
  have ht : r ≤ r - 1 := Nat.sInf_le hmem
  omega

lemma ramanujan_is_prime (growth : H1) {r : ℕ} (hr : IsRamanujan r) : r.Prime := by
  obtain ⟨k, hk, rfl⟩ := hr
  let r := ramanujan k
  change r.Prime
  have hr : 0 < r := by
    by_contra! h
    have hzero : r = 0 := by omega
    have hcount := ramanujan_threshold growth k 0 (show r ≤ 0 by omega)
    simpa using (not_le_of_gt hk : ¬ k ≤ 0) (by simpa using hcount)
  by_contra hnot
  have hsame : Nat.primeCounting r = Nat.primeCounting (r - 1) := by
    rw [Nat.primeCounting_sub_one]
    exact Nat.count_succ_eq_count (p := Nat.Prime) hnot
  have hhalf : Nat.primeCounting ((r - 1) / 2) ≤ Nat.primeCounting (r / 2) :=
    Nat.monotone_primeCounting (by omega)
  have hcount := ramanujan_threshold growth k r le_rfl
  have hpred := predecessor_below growth k hr
  change Nat.primeCounting (r - 1) - Nat.primeCounting ((r - 1) / 2) < k at hpred
  omega

lemma ramanujan_value (growth : H1) (k : ℕ) (hk : 1 ≤ k) :
    Nat.primeCounting (ramanujan k) - Nat.primeCounting (ramanujan k / 2) = k := by
  let r := ramanujan k
  change Nat.primeCounting r - Nat.primeCounting (r / 2) = k
  have hp : r.Prime := ramanujan_is_prime growth ⟨k, hk, rfl⟩
  have hstep : Nat.primeCounting r = Nat.primeCounting (r - 1) + 1 := by
    rw [Nat.primeCounting_sub_one]
    exact Nat.count_succ_eq_succ_count (p := Nat.Prime) hp
  have hhalf : Nat.primeCounting ((r - 1) / 2) ≤ Nat.primeCounting (r / 2) :=
    Nat.monotone_primeCounting (by omega)
  have hcount := ramanujan_threshold growth k r le_rfl
  have hpred := predecessor_below growth k hp.pos
  change Nat.primeCounting (r - 1) - Nat.primeCounting ((r - 1) / 2) < k at hpred
  omega

lemma ramanujan_unbounded (growth : H1) (B : ℕ) : ∃ r : ℕ, B < r ∧ IsRamanujan r := by
  let k := Nat.primeCounting B + 1
  refine ⟨ramanujan k, ?_, ⟨k, by dsimp [k]; omega, rfl⟩⟩
  by_contra! h
  have ht := ramanujan_threshold growth k B h
  dsimp [k] at ht
  omega

lemma next_prime_spec (p : ℕ) : (nextPrime p).Prime ∧ p < nextPrime p := by
  change sInf {q : ℕ | q.Prime ∧ p < q} ∈ {q : ℕ | q.Prime ∧ p < q}
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + 1)
  exact Nat.sInf_mem ⟨q, hprime, by omega⟩

lemma lo_spec (p : ℕ) : lo p ≤ p ∧ (0 < lo p → IsRamanujan (lo p)) := by
  let S : Set ℕ := {r : ℕ | IsRamanujan r ∧ r ≤ p}
  change sSup S ≤ p ∧ (0 < sSup S → IsRamanujan (sSup S))
  by_cases h : S.Nonempty
  · have hB : BddAbove S := ⟨p, fun _ hr => hr.2⟩
    have hr : IsRamanujan (sSup S) ∧ sSup S ≤ p := Nat.sSup_mem h hB
    exact ⟨hr.2, fun _ => hr.1⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

lemma hi_spec (growth : H1) (p : ℕ) : IsRamanujan (hi p) ∧ nextPrime p ≤ hi p := by
  change sInf {r : ℕ | IsRamanujan r ∧ nextPrime p ≤ r} ∈
    {r : ℕ | IsRamanujan r ∧ nextPrime p ≤ r}
  obtain ⟨r, hlt, hr⟩ := ramanujan_unbounded growth (nextPrime p)
  exact Nat.sInf_mem ⟨r, hr, hlt.le⟩

lemma prime_count_step {a b : ℕ} (hab : a < b) (hb : b.Prime) :
    Nat.primeCounting a + 1 ≤ Nat.primeCounting b := by
  calc
    _ ≤ Nat.primeCounting (b - 1) + 1 :=
      Nat.add_le_add_right (Nat.monotone_primeCounting (by omega)) 1
    _ = _ := by
      rw [Nat.primeCounting_sub_one]
      exact (Nat.count_succ_eq_succ_count (p := Nat.Prime) hb).symm

lemma prime_count_constant {a b : ℕ} (hab : a ≤ b)
    (hnone : ∀ r : ℕ, a < r → r ≤ b → ¬ r.Prime) :
    Nat.primeCounting b = Nat.primeCounting a := by
  have h : Nat.primesLE b = Nat.primesLE a := by
    ext r
    simp only [Nat.mem_primesLE]
    exact ⟨fun ⟨hrb, hp⟩ => ⟨not_lt.mp fun hlt => hnone r hlt hrb hp, hp⟩,
      fun ⟨hra, hp⟩ => ⟨hra.trans hab, hp⟩⟩
  rw [← Nat.primesLE_card_eq_primeCounting b, ← Nat.primesLE_card_eq_primeCounting a, h]

lemma half_prime_excludes (growth : H1) {a b r : ℕ} (hab : a ≤ b)
    (hsame : Nat.primeCounting b = Nat.primeCounting a)
    (hr : r.Prime) (halfr : a / 2 < r) (hrhalf : r ≤ b / 2) : ¬ IsRamanujan a := by
  rintro ⟨k, hk, hka⟩
  have ha := ramanujan_value growth k hk
  have hb := ramanujan_threshold growth k b (by rwa [hka])
  rw [hka] at ha
  have hrs := prime_count_step halfr hr
  have hrm := Nat.monotone_primeCounting hrhalf
  omega

lemma gap_endpoints (growth : H1) (halfGap : H2) {p : ℕ} (hgap : IsRecordGap p)
    (hpRam : IsRamanujan p) : ¬ IsRamanujan (nextPrime p) := by
  intro hqRam
  obtain ⟨r, hr, hpr, hrq⟩ := halfGap p hgap
  let q := nextPrime p
  change 2 * r ≤ q + 1 at hrq
  have hx : ¬ (2 * r).Prime := Nat.not_prime_mul (by decide) hr.ne_one
  by_cases hsmall : 2 * r < q
  · have hs : Nat.primeCounting (2 * r) = Nat.primeCounting p := by
      apply prime_count_constant hpr.le
      intro s hps hsr hs
      have hmem : s ∈ {u : ℕ | u.Prime ∧ p < u} := ⟨hs, hps⟩
      have hqs : q ≤ s := Nat.sInf_le hmem
      omega
    exact half_prime_excludes growth hpr.le hs hr (by omega) (by omega) hpRam
  · have hq := (next_prime_spec p).1
    have hneq : 2 * r ≠ q := fun h => hx (h.symm ▸ hq)
    have hlt : q < 2 * r := by omega
    have hs : Nat.primeCounting (2 * r) = Nat.primeCounting q := by
      apply prime_count_constant hlt.le
      intro s hqs hsr
      have heq : s = 2 * r := by omega
      simpa only [heq] using hx
    exact half_prime_excludes growth hlt.le hs hr (by omega) (by omega) hqRam

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214926.main := by
  intro growth halfGap p hgap
  obtain ⟨hlo, hloRam⟩ := lo_spec p
  obtain ⟨hq, hpq⟩ := next_prime_spec p
  obtain ⟨hhiRam, hhi⟩ := hi_spec growth p
  by_cases hlt : lo p < p
  · have ha := prime_count_step hlt hgap.1
    have hb := prime_count_step hpq hq
    have hc := Nat.monotone_primeCounting hhi
    omega
  · have heq : lo p = p := by omega
    have hpRam : IsRamanujan p := by
      have hpos : 0 < lo p := by rw [heq]; exact hgap.1.pos
      simpa only [heq] using hloRam hpos
    have hstrict : nextPrime p < hi p := by
      by_contra! h
      have heq' : nextPrime p = hi p := by omega
      exact gap_endpoints growth halfGap hgap hpRam (heq'.symm ▸ hhiRam)
    have ha := prime_count_step hpq hq
    have hb := prime_count_step hstrict (ramanujan_is_prime growth hhiRam)
    rw [heq]
    omega

end OMA.R_oeis_a214926_R1
