import FormalConjectures.ErdosProblems.«889»

/-!
# Erdos 889: `v₀ n > 1` outside eight exceptions (theorem of Erdos and Selfridge, 1967)

Shortened from the proof credited to @rorcores. Reused from that proof: a prime `q > k` dividing
`n + k` divides none of `n, …, n + k - 1`, so it is counted by `v n k`; only `k = 0, 1, 2` are
needed; `n`, `n + 1` are otherwise prime powers (`Nat.eq_prime_pow_of_unique_prime_dvd`), one of
them a power of `2`; the remaining case uses `n + 2`, the prime `3` and an odd prime factor;
the residues `1, 3, 9, 27` of `3 ^ c` modulo `80`, and `16` and `5` as the moduli for `2 ^ a`.

New here: argue by contradiction and use one uniform statement. If `v₀ n ≤ 1`, the prime `p` is
`2` or `3`, `p > k`, `p ∣ n + k`, and `m` is `n + k` or half of it (odd when `k = 2`), then `m` is
a power of `p`. Choosing `k ≡ -n` modulo `2` gives a power of `2`, choosing `k ≡ -n` modulo `3`
gives a power of `3`, and the residues modulo `80` and `32` finish by `omega`.
-/

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @Erdos889.erdos_889.variants.v0_gt_1 := by
  intro n h
  simp at h
  by_contra z
  have A p (b : p=2∨p=3) c : p=3∧(p^c%80=1∨p^c%80=3∨p^c%80=9∨p^c%80=27)∨p=2∧(p^c<3∨p^c=4∨p^c=8∨p^c=16∨p^c%32=0∧p^c%5>0) := by
    obtain rfl|rfl := b <;> induction c <;> omega
  have U k r m p : (p=2∨p=3)∧r*m=n+k∧m≠0∧(k<2∨k=2∧m%2=1)∧k<p∧p∣n+k → _ := fun ⟨b,f,g,i,j,l⟩ =>
    And.intro (Nat.eq_prime_pow_of_unique_prime_dvd g (p:=p) fun {d} x y => by
      have : k<d := by obtain rfl|_ := x.eq_two_or_odd <;> have := x.two_le <;> omega
      have := f▸y.mul_left r
      have : p.Prime := by obtain rfl|rfl := b <;> norm_num
      refine Finset.card_le_one.1 (show Erdos889.v n k≤1 from mod_cast iSup_le_iff.1 (not_lt.1 z) k) _ ?_ _ ?_ <;>
        refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨‹_›, ‹_›, by omega⟩, fun e q w => by
          simp at q
          have := Nat.le_of_dvd (by omega) (Nat.dvd_sub ‹_ ∣ n+k› w)
          omega⟩) (A p b m.primeFactorsList.length)
  have := U (n%2) 1 (n+n%2) 2 (by omega)
  by_cases n%6=4
  · have := U 2 2 (n/2+1) 3 (by omega)
    omega
  have := U (2*n%3) 1 (n+2*n%3) 3 (by omega)
  omega
