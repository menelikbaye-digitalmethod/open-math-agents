import OMAStatements.S_oeis_a329662
/- OEIS A329662; formal statement by @max-otc. Proof by Hermes for @my-other-github-account. -/
namespace A329662Proof
open OMA.S_oeis_a329662
private def PowT (k : ℕ) := ∃ m : ℕ, k = 2 ^ m
private def F (k : ℕ) : ℕ → Prop
  | 0 => PowT k
  | n+1 => ¬ PowT k ∧ F (step k) n

private theorem powTwoMul {k : ℕ} : PowT (2*k) ↔ PowT k := by
  constructor
  · rintro ⟨_ | m,h⟩
    · simp at h
    · exact ⟨m, by rw [pow_succ] at h; omega⟩
  · rintro ⟨m,rfl⟩; exact ⟨m+1, by rw [pow_succ]; omega⟩

private theorem largemem {k : ℕ} (h : 2 ≤ k) : k.primeFactors.sup id ∈ k.primeFactors := by
  have ne : k.primeFactors.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simp; omega)
  simpa using (Finset.sup_mem_of_nonempty (f := id) ne)

private theorem stepdouble {k : ℕ} (hk : 2 ≤ k) : step (2*k) = 2 * step k := by
  have hp := Nat.prime_of_mem_primeFactors (largemem hk)
  have hd := Nat.dvd_of_mem_primeFactors (largemem hk)
  have hl := hp.two_le
  have h2 : (2:ℕ).primeFactors = {2} := Nat.prime_two.primeFactors
  simp only [step, Nat.primeFactors_mul (by decide : (2:ℕ) ≠ 0) (by omega : k ≠ 0),
    h2, Finset.sup_union, Finset.sup_singleton, id_eq, sup_eq_right.mpr hl,
    Nat.mul_div_assoc 2 hd, Nat.mul_add]

private theorem Fdouble (n k : ℕ) (hk : 0 < k) : F (2*k) n ↔ F k n := by
  induction n generalizing k with
  | zero => exact powTwoMul
  | succ n ih =>
    change (¬ PowT (2*k) ∧ _) ↔ (¬ PowT k ∧ _)
    rw [powTwoMul]
    by_cases h : PowT k
    · simp [h]
    · have hk1 : 2 ≤ k := by
        by_contra! hh
        obtain rfl : k = 1 := by omega
        exact h ⟨0,rfl⟩
      rw [stepdouble hk1, ih (step k) (Nat.add_pos_left hk _)]

private theorem Fspec {k n : ℕ} : F k n ↔ PowT (step^[n] k) ∧ ∀ j < n, ¬ PowT (step^[j] k) := by
  induction n generalizing k with
  | zero => simp [F]
  | succ n ih =>
    simp only [F, ih, Function.iterate_succ_apply]
    constructor
    · rintro ⟨hk, hn, hs⟩; refine ⟨hn, ?_⟩; intro j hj; cases j with
      | zero => exact hk
      | succ j => simpa only [Function.iterate_succ_apply] using hs j (by omega)
    · rintro ⟨hn, hs⟩; exact ⟨hs 0 (by omega), hn, fun j hj => hs (j+1) (by omega)⟩

private theorem Fval {k n : ℕ} (h : F k n) : A331410 k = n := by
  obtain ⟨hn, hs⟩ := Fspec.mp h
  have hl : A331410 k ≤ n := Nat.sInf_le hn
  have hm : PowT (step^[A331410 k] k) := Nat.sInf_mem (s := {j | PowT (step^[j] k)}) ⟨n, hn⟩
  exact le_antisymm hl (by by_contra! hh; exact hs _ hh hm)

private theorem ofval {k n : ℕ} (h : A331410 k = n+1) : F k (n+1) := by
  let s := {j : ℕ | PowT (step^[j] k)}
  change sInf s = n+1 at h
  have ne : s.Nonempty := by
    by_contra! hh
    rw [hh] at h
    simp at h
  apply Fspec.mpr
  constructor
  · rw [← h]; exact Nat.sInf_mem ne
  · intro j hj hm
    have := Nat.sInf_le (s := s) hm
    omega

private theorem threeF (n : ℕ) : F (3^n) n := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    have ht : Nat.Prime 3 := by decide
    have hp : (3^(n+1) : ℕ).primeFactors.sup id = 3 := by simp [Nat.primeFactors_pow_succ, ht.primeFactors]
    constructor
    · rintro ⟨m, h⟩
      have hd : 3 ∣ (2:ℕ)^m := h ▸ dvd_pow_self 3 (by omega : n+1 ≠ 0)
      exact (by decide : ¬ 3 ∣ 2) (ht.dvd_of_dvd_pow hd)
    · have hs : step (3^(n+1)) = 2*(2*3^n) := by
        rw [step, hp, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 3)]; ring
      rw [hs, Fdouble _ _ (by positivity), Fdouble _ _ (by positivity)]; exact ih

private theorem earlier {k n : ℕ} (hk : 0 < k) (hf : F k (n+1)) : ∃ u, 0 < u ∧ u < k ∧ F u n := by
  obtain ⟨hn,hs⟩ := hf
  have hk2 : 2 ≤ k := by
    by_contra! hh
    obtain rfl : k = 1 := by omega
    exact hn ⟨0,rfl⟩
  let p := k.primeFactors.sup id
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (largemem hk2)
  have hd : p ∣ k := Nat.dvd_of_mem_primeFactors (largemem hk2)
  obtain ⟨q,hq⟩ := hd
  have hq0 : 0 < q := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hq; omega
  have he : 2 ∣ step k := by
    change 2 ∣ k + k / p
    rw [hq, Nat.mul_div_cancel_left _ hp.pos, ← Nat.add_one_mul]
    by_cases h : p = 2
    · -- if largest prime is two, k is itself a power of two
      exfalso; apply hn
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hk.ne' ?_⟩
      intro d hdp hdk
      have hle : d ≤ p := Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hdp,hdk,hk.ne'⟩)
      have := hdp.two_le
      omega
    · apply dvd_mul_of_dvd_left _ _
      obtain ⟨a,ha⟩ := hp.odd_of_ne_two h
      exact ⟨a+1, by omega⟩
  obtain ⟨u,hu⟩ := he
  refine ⟨u, ?_, ?_, ?_⟩
  · have hh : 0 < step k := Nat.add_pos_left hk _
    omega
  · have hl : k/p < k := Nat.div_lt_self hk hp.one_lt
    change k + k / p = 2*u at hu
    omega
  · rw [hu, Fdouble] at hs
    · exact hs
    · have hh : 0 < step k := Nat.add_pos_left hk _
      omega

theorem solved (n : ℕ) : a n < a (n+1) := by
  have he : Set.Nonempty {k : ℕ | 1 ≤ k ∧ A331410 k = n+1} :=
    ⟨3^(n+1), Nat.one_le_pow _ _ (by decide), Fval (threeF _)⟩
  have hm : 1 ≤ a (n+1) ∧ A331410 (a (n+1)) = n+1 := Nat.sInf_mem he
  obtain ⟨u,hu,hlt,hf⟩ := earlier hm.1 (ofval hm.2)
  exact lt_of_le_of_lt (Nat.sInf_le (s := {k : ℕ | 1 ≤ k ∧ A331410 k = n}) ⟨hu,Fval hf⟩) hlt
end A329662Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329662.main := A329662Proof.solved
