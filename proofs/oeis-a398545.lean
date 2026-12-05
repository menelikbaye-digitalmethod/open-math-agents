import OMAStatements.S_oeis_a398545
import Mathlib

/-!
OEIS A398545, assuming the prime tuples statement as given.

Any `n` primes greater than `n + 1` form a permitted set (no prime `r ≤ n` divides them), so the set
defining `a n` is nonempty and there is a permitted `T₀` with largest element `a n`. The shifts
`-q`, `q ∈ T₀`, are admissible: for a prime `p ≤ n` use the residue class that `T₀` misses, and for
`p > n` the `n` elements of `T₀` cannot cover all classes. So there are infinitely many `N` with
`N - q` prime for all `q ∈ T₀`. For such `N > 2 a(n) + 2 n + 4`: `N` is even, and the elements of
`T₀` are `n` Goldbach primes of `N` that are `≤ a n`, so the `n`-th one is `≤ a n`. Conversely the
first `n` Goldbach primes of `N` form a permitted set: they are odd, and none is congruent to `N`
modulo a prime `r ≤ n`, because `N - q ≥ N / 2 > r` is prime. Hence the `n`-th one is `≥ a n`.
-/

namespace OMA.A398545

open OMA.S_oeis_a398545

lemma exists_permitted (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, ∃ T : Finset ℕ, Permitted n T ∧ m ∈ T ∧ ∀ q ∈ T, q ≤ m := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      T = (Finset.range n).image (fun i => Nat.nth Nat.Prime (i + n + 2)) := ⟨_, rfl⟩
  have hTne : T.Nonempty := by
    rw [hT]
    exact ⟨_, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
  have hq : ∀ q ∈ T, q.Prime ∧ n + 2 ≤ q := by
    intro q hq
    rw [hT] at hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨Nat.prime_nth_prime _, ?_⟩
    have h1 := hmono.le_apply (x := i + n + 2)
    omega
  refine ⟨T.max' hTne, T, ⟨?_, ?_, ?_⟩, Finset.max'_mem T hTne, fun q hq => Finset.le_max' T q hq⟩
  · have hinj : Function.Injective (fun i => Nat.nth Nat.Prime (i + n + 2)) := by
      intro x y hxy
      have h1 : x + n + 2 = y + n + 2 := hmono.injective hxy
      omega
    rw [hT, Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro q hq'
    obtain ⟨hp, hge⟩ := hq q hq'
    exact ⟨hp, hp.odd_of_ne_two (by omega)⟩
  · intro r hr hrn
    refine ⟨0, hr.pos, ?_⟩
    intro q hq' h0
    obtain ⟨hp, hge⟩ := hq q hq'
    have hdvd : r ∣ q := Nat.dvd_of_mod_eq_zero h0
    have h1 := (Nat.prime_dvd_prime_iff_eq hr hp).1 hdvd
    omega

end OMA.A398545

open OMA.S_oeis_a398545 OMA.A398545 in
theorem OMA.solution : type_of% @OMA.S_oeis_a398545.main := by
  intro hPT n hn
  have ha_def : a n = sInf {m : ℕ | ∃ T : Finset ℕ, Permitted n T ∧ m ∈ T ∧ ∀ q ∈ T, q ≤ m} := rfl
  have hne : {m : ℕ | ∃ T : Finset ℕ, Permitted n T ∧ m ∈ T ∧ ∀ q ∈ T, q ≤ m}.Nonempty :=
    exists_permitted n hn
  have hmem := Nat.sInf_mem hne
  rw [← ha_def] at hmem
  obtain ⟨T₀, hperm, haT, hmax⟩ := hmem
  obtain ⟨hcard, hodd, hres⟩ := hperm
  have hadm : ∀ p : ℕ, p.Prime →
      ∃ c : ℤ, ∀ h ∈ T₀.image (fun q : ℕ => -(q : ℤ)), ¬ (p : ℤ) ∣ h - c := by
    intro p hp
    have hc0 : ∃ c₀ < p, ∀ q ∈ T₀, q % p ≠ c₀ := by
      by_cases hpn : p ≤ n
      · exact hres p hp hpn
      · have h1 : (T₀.image (· % p)).card < (Finset.range p).card := by
          rw [Finset.card_range]
          exact lt_of_le_of_lt Finset.card_image_le (by omega)
        obtain ⟨c₀, hc₀r, hc₀n⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
        exact ⟨c₀, Finset.mem_range.1 hc₀r,
          fun q hq h => hc₀n (Finset.mem_image.2 ⟨q, hq, h⟩)⟩
    obtain ⟨c₀, hc₀p, hc₀⟩ := hc0
    refine ⟨-(c₀ : ℤ), ?_⟩
    intro h hh hdvd
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hh
    have h2 : (p : ℤ) ∣ (q : ℤ) - (c₀ : ℤ) := by
      have h3 := (dvd_neg (a := (p : ℤ))).2 hdvd
      have e : -(-(q : ℤ) - -(c₀ : ℤ)) = (q : ℤ) - c₀ := by ring
      rw [e] at h3
      exact h3
    have h4 : c₀ ≡ q [MOD p] := (Nat.modEq_iff_dvd (n := p) (a := c₀) (b := q)).2 h2
    have h5 : q % p = c₀ % p := h4.symm
    rw [Nat.mod_eq_of_lt hc₀p] at h5
    exact hc₀ q hq h5
  have hinf := hPT (T₀.image (fun q : ℕ => -(q : ℤ))) hadm
  refine (hinf.sdiff (Set.finite_le_nat (2 * a n + 2 * n + 4))).mono ?_
  rintro N ⟨hN, hNbig⟩
  have hNbig' : 2 * a n + 2 * n + 4 < N := Nat.lt_of_not_le hNbig
  have hprimes : ∀ q ∈ T₀, q < N ∧ (N - q).Prime := by
    intro q hq
    obtain ⟨hpos, hpr⟩ := hN (-(q : ℤ)) (Finset.mem_image.2 ⟨q, hq, rfl⟩)
    have hlt : q < N := by omega
    refine ⟨hlt, ?_⟩
    have e : ((N : ℤ) + -(q : ℤ)).natAbs = N - q := by omega
    rw [e] at hpr
    exact hpr
  have haodd : Odd (a n) := (hodd _ haT).2
  have haN := hprimes _ haT
  have hEven : Even N := by
    have h1 : Odd (N - a n) := haN.2.odd_of_ne_two (by omega)
    have h2 := h1.add_odd haodd
    rw [Nat.sub_add_cancel haN.1.le] at h2
    exact h2
  refine ⟨hEven, ?_⟩
  show Nat.nth (fun p => p.Prime ∧ p ≤ N / 2 ∧ (N - p).Prime) (n - 1) = a n
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Prop, G = fun p => p.Prime ∧ p ≤ N / 2 ∧ (N - p).Prime := ⟨_, rfl⟩
  rw [← hG]
  classical
  have hGiff : ∀ p, G p ↔ p.Prime ∧ p ≤ N / 2 ∧ (N - p).Prime := by
    intro p
    rw [hG]
  have hT₀G : ∀ q ∈ T₀, G q := by
    intro q hq
    have h1 := hmax q hq
    exact (hGiff q).2 ⟨(hodd q hq).1, by omega, (hprimes q hq).2⟩
  have hcardG : ∀ hf : (Set.ofPred G).Finite, n - 1 < hf.toFinset.card := by
    intro hf
    have h1 : T₀ ⊆ hf.toFinset := fun q hq => (Set.Finite.mem_toFinset hf).2 (hT₀G q hq)
    have h2 := Finset.card_le_card h1
    omega
  have hGv : G (Nat.nth G (n - 1)) := Nat.nth_mem (n - 1) hcardG
  have hcount : Nat.count G (Nat.nth G (n - 1)) = n - 1 := Nat.count_nth hcardG
  apply le_antisymm
  · have h1 : n ≤ Nat.count G (a n + 1) := by
      rw [Nat.count_eq_card_filter_range]
      refine le_trans (le_of_eq hcard.symm) (Finset.card_le_card ?_)
      intro q hq
      rw [Finset.mem_filter, Finset.mem_range]
      have h2 := hmax q hq
      exact ⟨by omega, hT₀G q hq⟩
    have h2 : Nat.nth G (n - 1) < a n + 1 := Nat.nth_lt_of_lt_count (by omega)
    omega
  · rw [ha_def]
    apply Nat.sInf_le
    refine ⟨(Finset.range (Nat.nth G (n - 1) + 1)).filter G, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [← Nat.count_eq_card_filter_range, Nat.count_succ, if_pos hGv, hcount]
      omega
    · intro q hq
      obtain ⟨hqp, hqle, hqN⟩ := (hGiff q).1 (Finset.mem_filter.1 hq).2
      refine ⟨hqp, hqp.odd_of_ne_two ?_⟩
      rintro rfl
      have h1 : Even (N - 2) := by
        obtain ⟨t, ht⟩ := hEven
        exact ⟨t - 1, by omega⟩
      have h2 := (Nat.Prime.even_iff hqN).1 h1
      omega
    · intro r hr hrn
      refine ⟨N % r, Nat.mod_lt _ hr.pos, ?_⟩
      intro q hq heq
      obtain ⟨hqp, hqle, hqN⟩ := (hGiff q).1 (Finset.mem_filter.1 hq).2
      have hqN' : q ≤ N := by omega
      have hdvd : r ∣ N - q := (Nat.modEq_iff_dvd' hqN').1 heq
      have h3 := (Nat.prime_dvd_prime_iff_eq hr hqN).1 hdvd
      omega
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hGv⟩
    · intro q hq
      have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hq).1
      omega
