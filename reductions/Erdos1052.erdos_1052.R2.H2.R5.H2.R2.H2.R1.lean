import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2

/-! Split an odd-part descent at the steps that remove multiple factors of two. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2_H2_R1

-- Count the steps that remove more than one factor of two.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ m : ℕ, Odd m → 5 ≤ 2*m → ∀ S : Finset ℕ,
      let b := 2^(2*m)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ q n : ℕ, (∀ i < n, let p := d^[i] q
        p ∈ S ∧ ¬3 ∣ d p ∧ ¬5 ∣ d p) →
        ((Finset.range n).filter (fun i => 2*d (d^[i] q) ≠ 1+d^[i] q)).card ≤ K

-- Bound prime progressions of the second Cunningham kind in a balanced set.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ m : ℕ, Odd m → 5 ≤ 2*m → ∀ S : Finset ℕ,
      let b := 2^(2*m)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      ∀ t k : ℕ, 0 < t →
        (∀ j < k, let p := 2^j*t+1
          p ∈ S ∧ ¬3 ∣ ordCompl[2] (1+p) ∧ ¬5 ∣ ordCompl[2] (1+p)) → k ≤ K

private lemma block {P : ℕ → Prop} {d : ℕ → ℕ} {q k : ℕ}
    (good : ∀ i < k, P (d^[i] q) ∧ 1 < d^[i] q)
    (regular : ∀ i, i+1 < k → 2*d (d^[i] q) = 1+d^[i] q)
    (nonempty : 0 < k) :
    ∃ t : ℕ, 0 < t ∧ ∀ j < k, P (2^j*t+1) := by
  let last := k-1
  let t := d^[last] q - 1
  have hl : last < k := by dsimp [last]; omega
  have ht := (good last hl).2
  refine ⟨t, by dsimp [t]; omega, ?_⟩
  have eqn (j : ℕ) (hj : j < k) : 2^j*t+1 = d^[last-j] q := by
    induction j with
    | zero => simp [t, Nat.sub_add_cancel (by omega : 1 ≤ d^[last] q)]
    | succ j ih =>
      have hidx : (last-(j+1)).succ = last-j := by dsimp [last]; omega
      have hh := regular (last-(j+1)) (by omega)
      rw [← Function.iterate_succ_apply' d (last-(j+1)) q, hidx, ← ih (by omega)] at hh
      rw [pow_succ]
      nlinarith
  intro j hj
  rw [eqn j hj]
  exact (good _ (by omega)).1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2.H2 := by
  classical
  intro jumps progressions c hc hpow
  obtain ⟨J,hJ⟩ := jumps c hc hpow
  obtain ⟨L,hL⟩ := progressions c hc hpow
  refine ⟨(J+1)*(L+1), ?_⟩
  intro m hm ha S b u hs hsub hp bal d q n run
  let x := fun i : ℕ => d^[i] q
  let bad := fun i : ℕ => 2*d (x i) ≠ 1+x i
  let B := fun r : ℕ => ((Finset.range r).filter bad).card
  have cap : B n ≤ J := hJ m hm ha S hs hsub hp bal q n run
  have gap (a k : ℕ) (h : a+k ≤ n) (hk : 0 < k)
      (hf : ∀ j, j+1 < k → ¬bad (a+j)) : k ≤ L := by
    let P := fun p : ℕ => p ∈ S ∧ ¬3 ∣ d p ∧ ¬5 ∣ d p
    have shift (i : ℕ) : d^[i] (x a) = x (a+i) := by
      simp [x, Nat.add_comm a i, Function.iterate_add_apply]
    obtain ⟨t,ht,chain⟩ := block (P:=P) (d:=d) (q:=x a) (k:=k) (by
      intro i hi
      rw [shift]
      have hg := run (a+i) (by omega)
      exact ⟨hg,(hp _ hg.1).1.one_lt⟩) (by
        intro i hi
        rw [shift]
        exact not_not.mp (hf i hi)) hk
    exact hL m hm ha S hs hsub hp bal t k ht chain
  have bound (r : ℕ) (hr : r ≤ n) : r ≤ (B r+1)*(L+1) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      let E := (Finset.range r).filter bad
      by_cases he : E.Nonempty
      · let z := E.max' he
        have hz := Finset.mem_filter.mp (E.max'_mem he)
        have hzr : z < r := Finset.mem_range.mp hz.1
        have prior := ih z hzr (by omega)
        have incl : (Finset.range z).filter bad ⊂ E := by
          apply Finset.ssubset_iff_of_subset
            (Finset.filter_subset_filter _ (Finset.range_mono hzr.le)) |>.2
          exact ⟨z,E.max'_mem he,by simp⟩
        have inc : B z < B r := Finset.card_lt_card incl
        have tail : r-(z+1) ≤ L := by
          by_cases hh : 0 < r-(z+1)
          · apply gap (z+1) _ (by omega) hh
            intro j hj hb
            have mem : z+1+j ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hb⟩
            have := E.le_max' _ mem
            change z+1+j ≤ z at this
            omega
          · omega
        have mul : (B z+1)*(L+1) ≤ B r*(L+1) := Nat.mul_le_mul_right (L+1) inc
        rw [Nat.add_mul, one_mul]
        omega
      · by_cases hh : 0 < r
        · have g := gap 0 r (by omega) hh (by
            intro j hj hb
            exact he ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hb⟩⟩)
          rw [Nat.add_mul, one_mul]
          omega
        · omega
  exact (bound n le_rfl).trans (Nat.mul_le_mul_right _ (by omega))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2_H2_R1
