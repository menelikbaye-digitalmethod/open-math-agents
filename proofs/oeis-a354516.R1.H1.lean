import OMAReductions.R_oeis_a354516_R1
import Mathlib

/-!
# Proof of `oeis-a354516.R1.H1`

Proves that the number of solutions `m ≥ 2` to `m - gpf(m) = k` equals `⊤` when `k = 0`,
and equals `{p : ℕ | p.Prime ∧ p ∣ k ∧ gpf(k + p) = p}.encard` when `k > 0`.
-/

open OMA.S_oeis_a354516

private lemma sup_id_mem_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) :
    s.sup id ∈ s := by
  have hle1 : s.sup id ≤ s.max' hs :=
    Finset.sup_le fun x hx => Finset.le_max' s x hx
  have hle2 : s.max' hs ≤ s.sup id :=
    Finset.le_sup (f := id) (Finset.max'_mem s hs)
  have heq : s.sup id = s.max' hs := le_antisymm hle1 hle2
  rw [heq]
  exact Finset.max'_mem s hs

private lemma gpf_spec {m : ℕ} (hm : 2 ≤ m) :
    (gpf m).Prime ∧ gpf m ∣ m ∧ gpf m ≤ m := by
  have hm0 : m ≠ 0 := by omega
  have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_mem : m.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmin_prime, Nat.minFac_dvd m, hm0⟩
  have hmem : gpf m ∈ m.primeFactors :=
    sup_id_mem_of_nonempty ⟨m.minFac, hmin_mem⟩
  obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp hmem
  exact ⟨hp, hdvd, Nat.le_of_dvd (by omega) hdvd⟩

private lemma gpf_of_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  have hpf : p.primeFactors = {p} := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hqp, _⟩
      exact ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
    · rintro rfl
      exact ⟨hp, dvd_rfl, hp.ne_zero⟩
  unfold gpf
  rw [hpf, Finset.sup_singleton, id_eq]

private lemma infinite_primes_set : {p : ℕ | p.Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hp, by omega⟩

theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  by_cases hk : k = 0
  · subst hk
    simp only [ ↓reduceIte]
    unfold numSol
    apply Set.Infinite.encard_eq
    apply infinite_primes_set.mono
    intro p hp
    exact ⟨hp.two_le, by rw [gpf_of_prime hp, Nat.sub_self]⟩
  · simp only [hk, ↓reduceIte]
    unfold numSol
    have himg : (fun p : ℕ => k + p) '' {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p} =
        {m : ℕ | 2 ≤ m ∧ m - gpf m = k} := by
      ext m
      simp only [Set.mem_image]
      change (∃ p, (p.Prime ∧ p ∣ k ∧ gpf (k + p) = p) ∧ k + p = m) ↔
        (2 ≤ m ∧ m - gpf m = k)
      constructor
      · rintro ⟨p, ⟨hp, _, hgpf⟩, rfl⟩
        refine ⟨by have := hp.two_le; omega, ?_⟩
        rw [hgpf]
        omega
      · rintro ⟨hm2, hsub⟩
        obtain ⟨hp, hdvd, hle⟩ := gpf_spec hm2
        have hm_eq : k + gpf m = m := by omega
        have hdvd_k : gpf m ∣ k := by
          obtain ⟨c, hc⟩ := hdvd
          have hc1 : 1 ≤ c := by
            by_contra! hc0
            have hcz : c = 0 := by omega
            simp [hcz] at hc
            omega
          refine ⟨c - 1, ?_⟩
          rw [Nat.mul_sub_left_distrib, mul_one, ← hc]
          omega
        refine ⟨gpf m, ⟨hp, hdvd_k, ?_⟩, hm_eq⟩
        rw [hm_eq]
    have hinj : Function.Injective (fun p : ℕ => k + p) := fun _ _ h => add_left_cancel h
    rw [← himg, hinj.encard_image]
