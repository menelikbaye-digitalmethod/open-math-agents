import OMAReductions.R_Erdos1110_erdos_1110_R1

-- Credit: @Oceanswave
/-! Passing to a factorial modulus constructs strictly increasing pairwise coprime exceptions. -/

open scoped Classical

private lemma not_representable_of_not_antichain_sum {p q n : ℕ}
    (h : ∀ E : Finset (ℕ × ℕ),
      (∀ u ∈ E, ∀ v ∈ E, u ≠ v → ¬(u.1 ≤ v.1 ∧ u.2 ≤ v.2)) →
      ∑ u ∈ E, p ^ u.1 * q ^ u.2 ≠ n) :
    ¬ Erdos1110.Representable p q n := by
  rintro ⟨s, hs_sub, hs_anti, hs_sum⟩
  have powers (x : ℕ) (hx : x ∈ s) : ∃ e : ℕ × ℕ, p^e.1 * q^e.2 = x := by
    obtain ⟨a,b,h⟩ := hs_sub hx
    exact ⟨(a,b), h.symm⟩
  choose! φ hφ using powers
  have inj : Set.InjOn φ (s : Set ℕ) := by
    intro x hx y hy hxy
    rw [← hφ x hx, ← hφ y hy, hxy]
  let E : Finset (ℕ × ℕ) := s.image φ
  have hE_anti : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → ¬(u.1 ≤ v.1 ∧ u.2 ≤ v.2) := by
    intro u hu v hv huv ⟨h1, h2⟩
    obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hys, rfl⟩ := Finset.mem_image.mp hv
    have hxy_ne : x ≠ y := fun hxy => huv (congrArg φ hxy)
    have hdvd : x ∣ y := by
      rw [← hφ x hxs, ← hφ y hys]
      exact mul_dvd_mul (Nat.pow_dvd_pow p h1) (Nat.pow_dvd_pow q h2)
    exact hs_anti (Finset.mem_coe.mpr hxs) (Finset.mem_coe.mpr hys) hxy_ne hdvd
  have hE_sum : ∑ u ∈ E, p ^ u.1 * q ^ u.2 = n := by
    rw [Finset.sum_image (fun x hx y hy hxy => inj hx hy hxy)]
    rw [Finset.sum_congr rfl fun x hx => hφ x hx]
    exact hs_sum
  exact h E hE_anti hE_sum

/-- Choosing a witness coprime to the factorial of the previous maximum
simultaneously forces growth and coprimality with all previous terms. -/
theorem OMA.solution : OMA.R_Erdos1110_erdos_1110_R1.H1 := by
  classical
  intro hyp p q lt two cop exc
  let P := fun n => 2 ≤ n ∧ ¬ Erdos1110.Representable p q n
  obtain ⟨f, hf, hpair⟩ := exists_seq_of_forall_finset_exists P
    (fun x y => x < y ∧ Nat.Coprime x y) (by
      intro s hs
      let m := s.sup id
      obtain ⟨n, hcop, hsum⟩ := hyp p q lt two cop exc m.factorial (Nat.factorial_pos m)
      have hn : 2 ≤ n := by
        by_contra! small
        interval_cases n
        · exact hsum ∅ (by simp) (by simp)
        · exact hsum {(0,0)} (by simp) (by simp)
      have unit (h : n ∣ m.factorial) := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl n) h
      have large : m < n := by
        by_contra! small
        have := unit (Nat.dvd_factorial (by omega) small)
        omega
      refine ⟨n, ⟨hn, not_representable_of_not_antichain_sum hsum⟩, ?_⟩
      intro x hx
      have bound : x ≤ m := Finset.le_sup (f := id) hx
      have pos : 0 < x := (hs x hx).1.trans_lt' (by decide : 0 < 2)
      exact ⟨bound.trans_lt large, hcop.symm.coprime_dvd_left (Nat.dvd_factorial pos bound)⟩)
  have strict : StrictMono f := fun i j hij => (hpair i j hij).1
  refine ⟨Set.range f, Set.infinite_range_of_injective strict.injective, ?_, ?_⟩
  · apply Pairwise.range_pairwise
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hpair i j h).2
    · exact (hpair j i h).2.symm
  · rintro _ ⟨i, rfl⟩
    exact (hf i).2
