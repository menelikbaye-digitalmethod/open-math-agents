import OMAStatements.S_oeis_a358820
import Mathlib

open OMA.S_oeis_a358820

theorem a358820_eq (n : ℕ) (hn : 0 < n) : a n = leastEligible n (fun j _ => a j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a]

theorem a358820_ex (n : ℕ) (hn : 0 < n) : ∃ k, eligible n (fun j _ => a j) k := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes ((Finset.range n).sup a + 1)
  refine ⟨p ^ (n - 1), pow_pos hp.pos _, ?_, ?_⟩
  · unfold d
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    rw [show n - 1 + 1 = n by omega]
  · intro j hj hjn h
    have h1 : a j ≤ (Finset.range n).sup a := Finset.le_sup (Finset.mem_range.2 hjn)
    have h2 : p ≤ p ^ (n - 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    simp only at h
    omega

open Classical in
theorem a358820_spec (n : ℕ) (hn : 0 < n) : eligible n (fun j _ => a j) (a n) := by
  rw [a358820_eq n hn, leastEligible, dif_pos (a358820_ex n hn)]
  exact Nat.find_spec (a358820_ex n hn)

open Classical in
theorem a358820_min (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : eligible n (fun j _ => a j) k) :
    a n ≤ k := by
  rw [a358820_eq n hn, leastEligible, dif_pos (a358820_ex n hn)]
  exact Nat.find_min' _ hk

theorem a358820_inj (i j : ℕ) (hi : 0 < i) (hij : i < j) : a i ≠ a j :=
  (a358820_spec j (by omega)).2.2 i hi hij

theorem OMA.solution : type_of% @OMA.S_oeis_a358820.main := by
  refine ⟨fun n hn => (a358820_spec n hn).1, ?_, ?_⟩
  · intro i hi j hj h
    simp only [Set.mem_Ioi] at hi hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd h (a358820_inj i j hi hij)
    · exact hij
    · exact absurd h.symm (a358820_inj j i hj hij)
  · intro m hm
    simp only [Set.mem_Ioi] at hm
    by_contra hne
    have hne' : ∀ n, 0 < n → a n ≠ m := fun n hn h => hne ⟨n, hn, h⟩
    have hd : 0 < d m := by
      unfold d; exact Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩
    have hlt : ∀ t, 0 < t → a (d m * t) < m ∧ 0 < a (d m * t) := by
      intro t ht
      have hpos : 0 < d m * t := Nat.mul_pos hd ht
      have hle := a358820_min (d m * t) hpos m
        ⟨hm, Dvd.intro t rfl, fun j hj _ h => hne' j hj h⟩
      exact ⟨lt_of_le_of_ne hle (hne' _ hpos), (a358820_spec _ hpos).1⟩
    have hmaps : ∀ t ∈ Finset.Icc 1 m, a (d m * t) ∈ Finset.Icc 1 (m - 1) := by
      intro t ht
      rw [Finset.mem_Icc] at ht ⊢
      have := hlt t (by omega)
      omega
    have hinj : Set.InjOn (fun t => a (d m * t)) (Finset.Icc 1 m : Set ℕ) := by
      intro s hs t ht h
      simp only [Finset.coe_Icc, Set.mem_Icc] at hs ht
      by_contra hst
      rcases lt_or_gt_of_ne hst with h1 | h1
      · exact a358820_inj (d m * s) (d m * t) (Nat.mul_pos hd (by omega))
          (Nat.mul_lt_mul_of_pos_left h1 hd) h
      · exact a358820_inj (d m * t) (d m * s) (Nat.mul_pos hd (by omega))
          (Nat.mul_lt_mul_of_pos_left h1 hd) h.symm
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simp only [Nat.card_Icc] at this
    omega
