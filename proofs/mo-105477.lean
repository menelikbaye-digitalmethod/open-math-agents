import OMAStatements.S_mo_105477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_105477.main := by
  intro z y a _ hcov
  set t := (Finset.range z).filter Nat.Prime with ht
  have hs : ∀ i ∈ t, (id i : ℕ) ≠ 0 := fun i hi => by
    simp only [ht, Finset.mem_filter] at hi; exact hi.2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij
    simp only [ht, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    exact (Nat.coprime_primes hi.2 hj.2).mpr hij
  set c : ℕ → ℕ := fun p => p - (a p + z + 1) % p with hc
  have hrlt := Nat.chineseRemainderOfFinset_lt_prod c id hs pp
  have hr := (Nat.chineseRemainderOfFinset c id t hs pp).prop
  set r : ℕ := (Nat.chineseRemainderOfFinset c id t hs pp : ℕ) with hrdef
  simp only [id] at hrlt hr
  have hdiv : ∀ p, p.Prime → p < z → p ∣ z + 1 + r + a p := by
    intro p hp hpz
    have hmem : p ∈ t := by simp [ht, hp, hpz]
    have h1 := (hr p hmem).add_left (a p + z + 1)
    have h2 : p ∣ a p + z + 1 + c p := by
      simp only [hc]
      have hm := Nat.mod_lt (a p + z + 1) hp.pos
      have := Nat.div_add_mod (a p + z + 1) p
      refine ⟨(a p + z + 1) / p + 1, by rw [Nat.mul_succ]; omega⟩
    have h3 := (Nat.modEq_zero_iff_dvd.mpr h2)
    have := Nat.modEq_zero_iff_dvd.mp (h1.trans h3)
    have e : z + 1 + r + a p = a p + z + 1 + r := by ring
    rw [e]; exact this
  refine ⟨z + 1 + r, by omega, by omega, hdiv, ?_⟩
  intro k hk1 hky hpr
  obtain ⟨p, hp, hpz, hmod⟩ := hcov k hk1 hky
  have hd := hdiv p hp hpz
  have : p ∣ z + 1 + r + k := by
    have h1 : z + 1 + r + k ≡ z + 1 + r + a p [MOD p] := hmod.add_left _
    exact (Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  rcases hpr.eq_one_or_self_of_dvd p this with h | h
  · exact hp.one_lt.ne' h
  · omega
