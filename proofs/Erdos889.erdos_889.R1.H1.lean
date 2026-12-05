import OMAReductions.R_Erdos889_erdos_889_R1

/-!
# Erdos 889, bridge step H1

For a prime `p` dividing `n + k`, the condition that `p` divides none of `n + i` (`0 ≤ i < k`)
is equivalent to `k < p`:
* if `p ≤ k`, then `i = k - p < k` and `p ∣ (n + i) + p = n + k` gives `p ∣ n + i`;
* if `k < p` and `p ∣ n + i` with `i < k`, then `p ∣ (n + k) - (n + i) = k - i`, and
  `0 < k - i ≤ k < p`, a contradiction.
Hence `v n k` is the number of prime factors of `n + k` exceeding `k`. Given `M`, the
hypothesis (applied to `M + 1`) yields for all large `n` some `k` with `M + 1 ≤ v n k ≤ v₀ n`,
so `M < v₀ n` eventually, which is `v₀ → ⊤` in `ℕ∞`.
-/

open Filter Topology

namespace OMAProof.E889

theorem v_eq (n k : ℕ) :
    Erdos889.v n k = ((n + k).primeFactors.filter (fun p => k < p)).card := by
  unfold Erdos889.v
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ n + k := Nat.dvd_of_mem_primeFactors hp
  have hp1 := hpp.two_le
  constructor
  · intro h
    by_contra hle
    have hle' : p ≤ k := by omega
    apply h (k - p) (Finset.mem_range.mpr (by omega))
    have h1 : n + k = n + (k - p) + p := by omega
    rw [h1] at hdvd
    exact (Nat.dvd_add_self_right).mp hdvd
  · intro hkp i hi hdi
    rw [Finset.mem_range] at hi
    have h1 : n + k = n + i + (k - i) := by omega
    rw [h1] at hdvd
    have h2 : p ∣ k - i := (Nat.dvd_add_right hdi).mp hdvd
    have h3 := Nat.le_of_dvd (by omega) h2
    omega

end OMAProof.E889

open OMAProof.E889 in
theorem OMA.solution : OMA.R_Erdos889_erdos_889_R1.H1 := by
  intro h
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro M
  obtain ⟨N₀, hN⟩ := h (M + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := hN n hn
  rw [← v_eq] at hk
  unfold Erdos889.v₀
  calc (M : ℕ∞) < ((M + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self M
    _ ≤ (Erdos889.v n k : ℕ∞) := by exact_mod_cast hk
    _ ≤ ⨆ j, (Erdos889.v n j : ℕ∞) := le_iSup (fun j => (Erdos889.v n j : ℕ∞)) k
