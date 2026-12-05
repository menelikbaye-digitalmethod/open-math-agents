import OMAStatements.S_oeis_a238580

-- Problem: A238580: a(n) = |{0 < k <= n: 2*k + 1 and prime(k)*prime(n) - 2 are both prime}|.
-- Shorter proof of the refutation first found by @azmiozgen: a(29) = 1 (only k = 8 works),
-- but 29 is not in the printed list. Here prime k is matched, for all k <= 29 at once, with the
-- k-th entry of the primes below 110 (via Nat.nth_count), and a(29) is then evaluated by the kernel.

set_option maxRecDepth 100000 in
open OMA.S_oeis_a238580 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a238580.main) := by
  rintro ⟨-, h⟩
  have pr : ∀ k v, v.Prime → Nat.count Nat.Prime v = k - 1 → prime k = v := fun k v hv hc => by
    rw [prime, ← hc, Nat.nth_count hv]
  have e : ∀ k ∈ Finset.Icc 1 29, prime k = ((List.range 110).filter Nat.Prime).getD (k - 1) 0 := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    interval_cases k <;> exact pr _ _ (by decide +kernel) (by decide +kernel)
  exact absurd (h 29 (by norm_num) ((congrArg Finset.card (Finset.filter_congr fun k hk => by
    rw [e k hk, e 29 (by simp)]) : a 29 = ((Finset.Icc 1 29).filter fun k => (2 * k + 1).Prime ∧
    (((List.range 110).filter Nat.Prime).getD (k - 1) 0 *
      ((List.range 110).filter Nat.Prime).getD (29 - 1) 0 - 2).Prime).card).trans
    (by decide +kernel))) (by decide)
