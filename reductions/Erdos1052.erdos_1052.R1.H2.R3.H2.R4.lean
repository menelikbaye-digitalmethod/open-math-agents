import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3

/-! Every proper nonempty cut of the prime support of a unitary perfect number has a
prime-divisibility edge crossing it in each direction. Starting at two, this gives a bound on
the size of the support from local branching and the length of chains without shortcuts. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R4 of step Erdos1052.erdos_1052.R1.H2.R3.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4

open Finset

/-- Every nonempty subset closed under prime divisors of its unitary factors is the entire
support. On the complement the partial abundancy would otherwise be an integer between 1 and 2. -/
theorem closed_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (hne : S.Nonempty)
    (hclosed : ∀ r ∈ S, ∀ p ∈ n.primeFactors, p ∣ 1 + r ^ n.factorization r → p ∈ S) :
    n.primeFactors = S := by
  classical
  let T := n.primeFactors \ S
  let w := fun p : ℕ => p ^ n.factorization p
  let A := fun s : Finset ℕ => ∏ p ∈ s, (1 + w p)
  let B := fun s : Finset ℕ => ∏ p ∈ s, w p
  by_contra hnequal
  have hT : T.Nonempty := by
    by_contra! hempty
    exact hnequal (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
      (show n.primeFactors \ S = ∅ from hempty)) hS)
  have hTsub : T ⊆ n.primeFactors := Finset.sdiff_subset
  have hpos (s : Finset ℕ) (hs : s ⊆ n.primeFactors) (p : ℕ) (hp : p ∈ s) :
      0 < w p := pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _
  have hlt (s : Finset ℕ) (hs : s ⊆ n.primeFactors) (hsne : s.Nonempty) : B s < A s :=
    Finset.prod_lt_prod_of_nonempty (g := fun p => 1 + w p) (hpos s hs) (fun p _ => by omega) hsne
  have hbal : A T * A S = 2 * (B T * B S) := by
    dsimp only [A, B, T, w]
    rw [Finset.prod_sdiff hS, Finset.prod_sdiff hS,
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne']
  have hcop : (B T).Coprime (A S) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    apply Nat.Coprime.pow_left
    apply (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors (hTsub hp))).mpr
    exact fun hd => (Finset.mem_sdiff.mp hp).2 (hclosed r hr p (hTsub hp) hd)
  have hdvd : B T ∣ A T := hcop.dvd_mul_right.mp (hbal ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨k, hk⟩ := hdvd
  have ht := hlt T hTsub hT
  have hs := hlt S hS hne
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  have hge : 2 * B T ≤ A T := by simpa [hk, mul_comm] using Nat.mul_le_mul_left (B T) hk2
  have hposT := Finset.prod_pos (hpos T hTsub)
  have hbad := calc
    2 * (B T * B S) < (2 * B T) * A S := by
      rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hs (by positivity)
    _ ≤ A T * A S := Nat.mul_le_mul_right _ hge
  omega

/-- Reconstruct a path to a vertex first seen at step d. Every vertex on the path
is itself first seen at the corresponding step. -/
theorem first_path (f : ℕ → Finset ℕ) (s : ℕ → Finset ℕ) (s0 : s 0 = {2})
    (step : ∀ i, s (i+1) = s i ∪ (s i).biUnion f) :
    ∀ (d v : ℕ), v ∈ s d → (∀ j < d, v ∉ s j) →
      ∃ w : ℕ → ℕ, w 0 = 2 ∧ w d = v ∧
        (∀ i ≤ d, w i ∈ s i ∧ ∀ j < i, w i ∉ s j) ∧
        ∀ i < d, w (i+1) ∈ f (w i) := by
  intro d
  induction d with
  | zero =>
    intro v hv _
    have heq : v = 2 := by simpa [s0] using hv
    subst v
    exact ⟨fun _ => 2, rfl, rfl, by simp [s0], by simp⟩
  | succ d ih =>
    intro v hv hnew
    rw [step, Finset.mem_union] at hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_biUnion.mp (hv.resolve_left (hnew d (by omega)))
    have hunew (j : ℕ) (hj : j < d) : u ∉ s j := by
      intro huj
      apply hnew (j+1) (by omega)
      rw [step]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huj, huv⟩)
    obtain ⟨w, hw0, hwd, hwm, hwe⟩ := ih u hu hunew
    let w' := Function.update w (d+1) v
    have hagree (j : ℕ) (hj : j ≤ d) : w' j = w j :=
      Function.update_of_ne (by omega) ..
    have hlast : w' (d+1) = v := Function.update_self ..
    refine ⟨w', (hagree 0 (by omega)).trans hw0, hlast, ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hl
      · rw [hlast]
        exact ⟨by rw [step]; exact Finset.mem_union.mpr hv, hnew⟩
      · rw [hagree i (by omega)]
        exact hwm i (by omega)
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · simpa [hlast, hagree _ (le_refl _), hwd] using huv
      · simpa [hagree _ (show i+1 ≤ d by omega), hagree i (by omega)] using hwe i hl

/-- A simple odd prime can only lead to an odd prime at most half its successor. -/
theorem simple_edge {r q : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ 1+r) : 2*q ≤ 1+r := by
  obtain ⟨k, hk⟩ := hdvd
  have hodd := hr.odd_of_ne_two hr2
  have hqodd := hq.odd_of_ne_two hq2
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all [Nat.odd_iff]
    omega
  simpa [hk, Nat.mul_comm] using Nat.mul_le_mul_left q hk2

/-- Uniform branching bound for the odd targets of one prime power. -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    ∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b

/-- Under bounded branching, every sufficiently long divisibility chain starting at two
either revisits a prime or admits a forward shortcut. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ d : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    ∀ w : ℕ → ℕ, w 0 = 2 → (∀ i ≤ d+1, w i ∈ n.primeFactors) →
    (∀ i < d+1, w (i+1) ∣ 1 + w i ^ n.factorization (w i)) →
    (∀ i < d+1, w i ≠ 2 → n.factorization (w i) = 1 →
      2 * w (i+1) ≤ 1 + w i) →
    ∃ i j : ℕ, i < j ∧ j ≤ d+1 ∧
      (w i = w j ∨ (i+1 < j ∧ w j ∣ 1 + w i ^ n.factorization (w i)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H2 := by
  classical
  intro h1 h2
  obtain ⟨b, hb⟩ := h1
  obtain ⟨d, hd⟩ := h2 b
  refine ⟨∑ i ∈ Finset.range d, b^(i+1), ?_⟩
  intro n hn ha hrep _
  let f := fun r : ℕ => (n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r
  let s : ℕ → Finset ℕ := fun k => Nat.rec (motive := fun _ => Finset ℕ) ({2} : Finset ℕ) (fun _ t => t ∪ t.biUnion f) k
  have s0 : s 0 = {2} := rfl
  have step (i : ℕ) : s (i+1) = s i ∪ (s i).biUnion f := rfl
  have h2dvd : 2 ∣ n := (dvd_pow_self 2 (show padicValNat 2 n ≠ 0 by omega)).trans pow_padicValNat_dvd
  have hmem2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have htwo (k : ℕ) : 2 ∈ s k := by
    induction k with
    | zero => simp [s0]
    | succ k ih => rw [step]; exact Finset.mem_union_left _ ih
  have hsub (k : ℕ) : s k ⊆ n.primeFactors := by
    induction k with
    | zero => simpa [s0] using hmem2
    | succ k ih =>
      rw [step]
      apply Finset.union_subset ih
      intro p hp
      obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1
  have hmono : Monotone s := monotone_nat_of_le_succ fun k => by
    rw [step]; exact Finset.subset_union_left
  -- New vertices at level k+2 must come from level k+1's new vertices.
  have hlayer (k : ℕ) : (s (k+1) \ s k).card ≤ b^(k+1) := by
    induction k with
    | zero =>
      have h := (s 0).card_biUnion_le_card_mul f b (fun r hr => hb n hn hrep r (hsub 0 hr))
      have hinc : s 1 \ s 0 ⊆ (s 0).biUnion f := by
        intro v hv
        exact (Finset.mem_union.mp (step 0 ▸ (Finset.mem_sdiff.mp hv).1)).resolve_left
          (Finset.mem_sdiff.mp hv).2
      simpa [s0] using (Finset.card_le_card hinc).trans h
    | succ k ih =>
      have hinc : s (k+2) \ s (k+1) ⊆ (s (k+1) \ s k).biUnion f := by
        intro v hv
        obtain ⟨hm, hnew⟩ := Finset.mem_sdiff.mp hv
        rw [step (k+1)] at hm
        obtain ⟨u, hu, huv⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hm).resolve_left hnew)
        have hprev : u ∉ s k := by
          intro huold
          apply hnew
          rw [step]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huold, huv⟩)
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, hprev⟩, huv⟩
      calc
        _ ≤ _ := Finset.card_le_card hinc
        _ ≤ (s (k+1) \ s k).card * b := Finset.card_biUnion_le_card_mul _ f b
          (fun r hr => hb n hn hrep r (hsub (k+1) (Finset.mem_sdiff.mp hr).1))
        _ ≤ b^(k+1) * b := Nat.mul_le_mul_right _ ih
        _ = _ := (pow_succ ..).symm
  have hcard (k : ℕ) : (s k).card ≤ 1 + ∑ i ∈ Finset.range k, b^(i+1) := by
    induction k with
    | zero => simp [s0]
    | succ k ih =>
      have hsplit := Finset.card_sdiff_add_card_eq_card (hmono (Nat.le_succ k))
      change (s (k+1) \ s k).card + (s k).card = (s (k+1)).card at hsplit
      have h := hlayer k
      rw [Finset.sum_range_succ]
      omega
  have hclosed : ∀ r ∈ s d, ∀ p ∈ n.primeFactors, p ∣ 1 + r ^ n.factorization r → p ∈ s d := by
    intro r hr p hp hdiv
    apply Classical.byContradiction
    intro hnot
    have hodd : p ≠ 2 := fun he => hnot (he ▸ htwo d)
    have hpnext : p ∈ s (d+1) := by
      rw [step]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hodd, hp⟩, hdiv⟩⟩)
    obtain ⟨w, hw0, _, hwi, hwe⟩ := first_path f s s0 step (d+1) p hpnext
      (fun j hj hjp => hnot (hmono (by omega : j ≤ d) hjp))
    obtain ⟨i, j, hij, hj, hcase⟩ := hd n hn hrep (hb n hn hrep) w hw0
      (fun i hi => hsub i (hwi i hi).1) (fun i hi => (Finset.mem_filter.mp (hwe i hi)).2)
      (by
        intro i hi hr2 he
        have hm := Finset.mem_filter.mp (hwe i hi)
        exact simple_edge (Nat.prime_of_mem_primeFactors (hsub i (hwi i (by omega)).1)) hr2
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hm.1))
          (Finset.mem_erase.mp hm.1).1 (by simpa [he] using hm.2))
    have hi := (hwi i (by omega)).1
    rcases hcase with he | ⟨hgap, hskip⟩
    · exact (hwi j hj).2 i hij (he ▸ hi)
    · have hj2 : w j ≠ 2 := fun he => (hwi j hj).2 0 (by omega) (he ▸ htwo 0)
      apply (hwi j hj).2 (i+1) hgap
      rw [step]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w i, hi, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hj2, hsub j (hwi j hj).1⟩, hskip⟩⟩)
  have hall := closed_support hn (hsub d) ⟨2, htwo d⟩ hclosed
  have hcount := hcard d
  rw [← hall] at hcount
  have herase := Finset.card_erase_add_one hmem2
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4
