import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2

-- Reduction CarmichaelTotient.charmichaelTotient.R2.H2.R1 of step CarmichaelTotient.charmichaelTotient.R2.H2
-- Credit: @tenfef

/-!
# Valuation-Free Mod-3-Barrier-Breaking Reduction of Case II (`v_2 = 2, v_3 ≥ 3`)

Eliminates the valuation function `v : ℕ → ℕ`, unitary subsets `U`, cancellation factors `f`,
and exclusion clauses from `R2.H2`, reducing Case II to two pure finite prime-closure statements:
- `H1`: Mod-3-barrier-broken closure — seeded by `{2, 3, 7, 19, 43, 127}` together with one prime in
  `{29, 173, 509}` (all `≡ 2 (mod 3)`, forced via Lemma G when `v 7 = 2`, `v 43 = 2`, or
  `v 127 = 2`).
- `H2`: High-exponent closure (`v 3, v 7, v 43, v 127 ≥ 3`) — unlocking exponent `2` simultaneously
  on `3`, `7`, `43`, and `127` in a single unified prime-closure rule.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R1

open Nat

lemma prod_ite_one {S T : Finset ℕ} (hTS : T ⊆ S) :
    (∏ r ∈ S, r ^ (if r ∈ T then 1 else 0)) = ∏ r ∈ T, r := by
  classical
  calc
    (∏ r ∈ S, r ^ (if r ∈ T then 1 else 0))
        = ∏ r ∈ T, r ^ (if r ∈ T then 1 else 0) := by
          refine (Finset.prod_subset hTS ?_).symm
          intro r _ hrT
          simp [hrT]
    _ = ∏ r ∈ T, r := by
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [hr]

lemma prod_single_two {S : Finset ℕ} (h2S : 2 ∈ S) :
    (∏ r ∈ S, r ^ (if r = 2 then 1 else 0)) = 2 := by
  classical
  have hsub : ({2} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h2S
  calc
    (∏ r ∈ S, r ^ (if r = 2 then 1 else 0))
        = ∏ r ∈ ({2} : Finset ℕ), r ^ (if r = 2 then 1 else 0) := by
          refine (Finset.prod_subset hsub ?_).symm
          intro r _ hr
          simp [Finset.mem_singleton.not.mp hr]
    _ = 2 := by simp

lemma prod_nine_ite {S T : Finset ℕ} (h3S : 3 ∈ S) (hTS : T ⊆ S) (h3T : 3 ∉ T) :
    (∏ r ∈ S, r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0)) = 9 * ∏ r ∈ T, r := by
  classical
  have hdisj : Disjoint ({3} : Finset ℕ) T := Finset.disjoint_singleton_left.mpr h3T
  have hsub : ({3} : Finset ℕ) ∪ T ⊆ S :=
    Finset.union_subset (Finset.singleton_subset_iff.mpr h3S) hTS
  calc
    (∏ r ∈ S, r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0))
        = ∏ r ∈ ({3} : Finset ℕ) ∪ T, r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0) := by
          refine (Finset.prod_subset hsub ?_).symm
          intro r _ hrUT
          have h3ne : r ≠ 3 := fun h => hrUT (Finset.mem_union_left T (by simp [h]))
          have hrT : r ∉ T := fun h => hrUT (Finset.mem_union_right {3} h)
          simp [h3ne, hrT]
    _ = (∏ r ∈ ({3} : Finset ℕ), r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0)) *
        (∏ r ∈ T, r ^ (if r = 3 then 2 else if r ∈ T then 1 else 0)) := Finset.prod_union hdisj
    _ = 9 * ∏ r ∈ T, r := by
          rw [Finset.prod_singleton]
          simp only [↓reduceIte, show (3 : ℕ) ^ 2 = 9 by norm_num]
          congr 1
          refine Finset.prod_congr rfl fun r hrT => ?_
          have h3ne : r ≠ 3 := fun h => h3T (h ▸ hrT)
          simp [h3ne, hrT]

lemma prod_four_boosted {S T : Finset ℕ} {a3 a7 a43 a127 : ℕ}
    (h3 : 3 ∈ S) (h7 : 7 ∈ S) (h43 : 43 ∈ S) (h127 : 127 ∈ S)
    (hTS : T ⊆ S \ {3, 7, 43, 127}) :
    (∏ r ∈ S, r ^ (if r = 3 then a3 else if r = 7 then a7 else if r = 43 then a43
        else if r = 127 then a127 else if r ∈ T then 1 else 0)) =
      3 ^ a3 * 7 ^ a7 * 43 ^ a43 * 127 ^ a127 * ∏ r ∈ T, r := by
  classical
  set A : Finset ℕ := {3, 7, 43, 127}
  have hAS : A ⊆ S := by
    intro r hr
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro r hrA hrT
    exact (Finset.mem_sdiff.mp (hTS hrT)).2 hrA
  have hAT : A ∪ T ⊆ S := Finset.union_subset hAS (Finset.Subset.trans hTS Finset.sdiff_subset)
  calc
    (∏ r ∈ S, r ^ (if r = 3 then a3 else if r = 7 then a7 else if r = 43 then a43
        else if r = 127 then a127 else if r ∈ T then 1 else 0))
        = ∏ r ∈ A ∪ T, r ^ (if r = 3 then a3 else if r = 7 then a7 else if r = 43 then a43
            else if r = 127 then a127 else if r ∈ T then 1 else 0) := by
          refine (Finset.prod_subset hAT ?_).symm
          intro r _ hrAT
          have hrA : r ∉ A := fun h => hrAT (Finset.mem_union_left T h)
          have hrT : r ∉ T := fun h => hrAT (Finset.mem_union_right A h)
          have h3ne : r ≠ 3 := fun h => hrA (by simp [A, h])
          have h7ne : r ≠ 7 := fun h => hrA (by simp [A, h])
          have h43ne : r ≠ 43 := fun h => hrA (by simp [A, h])
          have h127ne : r ≠ 127 := fun h => hrA (by simp [A, h])
          simp [h3ne, h7ne, h43ne, h127ne, hrT]
    _ = (∏ r ∈ A, r ^ (if r = 3 then a3 else if r = 7 then a7 else if r = 43 then a43
            else if r = 127 then a127 else if r ∈ T then 1 else 0)) *
        (∏ r ∈ T, r ^ (if r = 3 then a3 else if r = 7 then a7 else if r = 43 then a43
            else if r = 127 then a127 else if r ∈ T then 1 else 0)) := Finset.prod_union hdisj
    _ = (3 ^ a3 * 7 ^ a7 * 43 ^ a43 * 127 ^ a127) * ∏ r ∈ T, r := by
          congr 1
          · simp [A, mul_assoc]
          · refine Finset.prod_congr rfl fun r hrT => ?_
            have hrA : r ∉ A := (Finset.mem_sdiff.mp (hTS hrT)).2
            have h3ne : r ≠ 3 := fun h => hrA (by simp [A, h])
            have h7ne : r ≠ 7 := fun h => hrA (by simp [A, h])
            have h43ne : r ≠ 43 := fun h => hrA (by simp [A, h])
            have h127ne : r ≠ 127 := fun h => hrA (by simp [A, h])
            simp [h3ne, h7ne, h43ne, h127ne, hrT]

lemma prime_dvd_63 {r : ℕ} (hr : r.Prime) (hd : r ∣ 63) : r = 3 ∨ r = 7 := by
  have hd' : r ∣ 3 * (3 * 7) := hd
  rcases hr.dvd_mul.mp hd' with h3 | h21
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3)
  · rcases hr.dvd_mul.mp h21 with h3 | h7
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h7)

lemma prime_dvd_126 {r : ℕ} (hr : r.Prime) (hd : r ∣ 126) : r = 2 ∨ r = 3 ∨ r = 7 := by
  have hd' : r ∣ 2 * 63 := hd
  rcases hr.dvd_mul.mp hd' with h2 | h63
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  · exact Or.inr (prime_dvd_63 hr h63)

/-- Mod-3-barrier-broken pure finite prime closure in Case II (`v_2 = 2, v_3 ≥ 3`). -/
def H1 : Prop :=
  ¬ ∃ S : Finset ℕ,
    (∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ 3 ∈ S ∧ 7 ∈ S ∧ 19 ∈ S ∧ 43 ∈ S ∧ 127 ∈ S ∧
    (29 ∈ S ∨ 173 ∈ S ∨ 509 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S → (∏ r ∈ T, r + 1).Prime → ∏ r ∈ T, r + 1 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S → 3 ∉ T → (9 * ∏ r ∈ T, r + 1).Prime → 9 * ∏ r ∈ T, r + 1 ∈ S)

/-- High-exponent pure finite prime closure in Case II (`v_2 = 2, v_3, v_7, v_43, v_127 ≥ 3`). -/
def H2 : Prop :=
  ¬ ∃ S : Finset ℕ,
    (∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ 3 ∈ S ∧ 7 ∈ S ∧ 19 ∈ S ∧ 43 ∈ S ∧ 127 ∈ S ∧
    (∀ T : Finset ℕ, T ⊆ S \ {3, 7, 43, 127} → ∀ a3 a7 a43 a127 : ℕ,
      a3 ≤ 2 → a7 ≤ 2 → a43 ≤ 2 → a127 ≤ 2 →
      (3 ^ a3 * 7 ^ a7 * 43 ^ a43 * 127 ^ a127 * ∏ r ∈ T, r + 1).Prime →
      3 ^ a3 * 7 ^ a7 * 43 ^ a43 * 127 ^ a127 * ∏ r ∈ T, r + 1 ∈ S)

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R2.H2 := by
  intro h1 h2
  classical
  rintro ⟨S, v, hSp, h2S, hv2, h3S, hv3, hclosed, _⟩
  have hSprimes : ∀ p ∈ S, p.Prime := fun p hp => (hSp p hp).1
  have hclose_empty : ∀ T : Finset ℕ, T ⊆ S → (∏ r ∈ T, r + 1).Prime → ∏ r ∈ T, r + 1 ∈ S := by
    intro T hTS hP
    set P := ∏ r ∈ T, r + 1
    have hres := hclosed ∅ {P} (fun r => if r ∈ T then 1 else 0) 1
      (Finset.empty_subset _) (by simp)
      (fun r hr => by
        have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
        split_ifs <;> omega)
      (fun r hr hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (by have := hr.two_le; omega))
      (Finset.singleton_nonempty P)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hP)
      (by
        simp only [Finset.prod_singleton, Finset.prod_empty, Finset.sdiff_empty, one_mul]
        rw [prod_ite_one hTS]
        omega)
    obtain ⟨q, hq, hqS⟩ := hres
    rwa [Finset.mem_singleton.mp hq] at hqS
  have hclose_nine : ∀ T : Finset ℕ, T ⊆ S → 3 ∉ T →
      (9 * ∏ r ∈ T, r + 1).Prime → 9 * ∏ r ∈ T, r + 1 ∈ S := by
    intro T hTS h3T hP
    set P := 9 * ∏ r ∈ T, r + 1
    have hres := hclosed ∅ {P} (fun r => if r = 3 then 2 else if r ∈ T then 1 else 0) 1
      (Finset.empty_subset _) (by simp)
      (fun r hr => by
        have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
        split_ifs with h3e
        · subst h3e; omega
        · omega
        · omega)
      (fun r hr hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (by have := hr.two_le; omega))
      (Finset.singleton_nonempty P)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hP)
      (by
        simp only [Finset.prod_singleton, Finset.prod_empty, Finset.sdiff_empty, one_mul]
        rw [prod_nine_ite h3S hTS h3T]
        omega)
    obtain ⟨q, hq, hqS⟩ := hres
    rwa [Finset.mem_singleton.mp hq] at hqS
  have h7S : 7 ∈ S := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ S := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    simpa using hclose_empty {2, 3} hsub (by norm_num)
  have h19S : 19 ∈ S := by
    have hsub : ({2} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h2S
    simpa using hclose_nine {2} hsub (by decide) (by norm_num)
  have h43S : 43 ∈ S := by
    have hsub : ({2, 3, 7} : Finset ℕ) ⊆ S := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    simpa using hclose_empty {2, 3, 7} hsub (by norm_num)
  have h127S : 127 ∈ S := by
    have hsub : ({2, 7} : Finset ℕ) ⊆ S := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    simpa using hclose_nine {2, 7} hsub (by decide) (by norm_num)
  by_cases hv7 : v 7 = 2
  · have h29S : 29 ∈ S := by
      have h2S7 : 2 ∈ S \ {7} := Finset.mem_sdiff.mpr ⟨h2S, by decide⟩
      have h3S7 : 3 ∈ S \ {7} := Finset.mem_sdiff.mpr ⟨h3S, by decide⟩
      have hres := hclosed {7} {29} (fun r => if r = 2 then 1 else 0) 3
        (Finset.singleton_subset_iff.mpr h7S)
        (fun p hp r hr hd => by
          rw [Finset.mem_singleton.mp hp] at hd
          rcases prime_dvd_126 hr (dvd_trans hd (by norm_num : 6 ∣ 126)) with rfl | rfl | rfl
          · exact h2S
          · exact h3S
          · exact h7S)
        (fun r hr => by
          have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
          split_ifs <;> omega)
        (fun r hr hd => by
          have hreq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hd
          exact hreq ▸ h3S7)
        (Finset.singleton_nonempty 29)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; norm_num)
        (by
          simp only [Finset.prod_singleton, hv7]
          rw [prod_single_two h2S7]
          norm_num)
      obtain ⟨q, hq, hqS⟩ := hres
      rwa [Finset.mem_singleton.mp hq] at hqS
    exact h1 ⟨S, hSprimes, h2S, h3S, h7S, h19S, h43S, h127S, Or.inl h29S, hclose_empty, hclose_nine⟩
  by_cases hv43 : v 43 = 2
  · have h173S : 173 ∈ S := by
      have h2S43 : 2 ∈ S \ {43} := Finset.mem_sdiff.mpr ⟨h2S, by decide⟩
      have h3S43 : 3 ∈ S \ {43} := Finset.mem_sdiff.mpr ⟨h3S, by decide⟩
      have h7S43 : 7 ∈ S \ {43} := Finset.mem_sdiff.mpr ⟨h7S, by decide⟩
      have hres := hclosed {43} {173} (fun r => if r = 2 then 1 else 0) 21
        (Finset.singleton_subset_iff.mpr h43S)
        (fun p hp r hr hd => by
          rw [Finset.mem_singleton.mp hp] at hd
          rcases prime_dvd_126 hr (dvd_trans hd (by norm_num : 42 ∣ 126)) with rfl | rfl | rfl
          · exact h2S
          · exact h3S
          · exact h7S)
        (fun r hr => by
          have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
          split_ifs <;> omega)
        (fun r hr hd => by
          rcases prime_dvd_63 hr (dvd_trans hd (by norm_num : 21 ∣ 63)) with rfl | rfl
          · exact h3S43
          · exact h7S43)
        (Finset.singleton_nonempty 173)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; norm_num)
        (by
          simp only [Finset.prod_singleton, hv43]
          rw [prod_single_two h2S43]
          norm_num)
      obtain ⟨q, hq, hqS⟩ := hres
      rwa [Finset.mem_singleton.mp hq] at hqS
    exact h1 ⟨S, hSprimes, h2S, h3S, h7S, h19S, h43S, h127S, Or.inr (Or.inl h173S), hclose_empty, hclose_nine⟩
  by_cases hv127 : v 127 = 2
  · have h509S : 509 ∈ S := by
      have h2S127 : 2 ∈ S \ {127} := Finset.mem_sdiff.mpr ⟨h2S, by decide⟩
      have h3S127 : 3 ∈ S \ {127} := Finset.mem_sdiff.mpr ⟨h3S, by decide⟩
      have h7S127 : 7 ∈ S \ {127} := Finset.mem_sdiff.mpr ⟨h7S, by decide⟩
      have hres := hclosed {127} {509} (fun r => if r = 2 then 1 else 0) 63
        (Finset.singleton_subset_iff.mpr h127S)
        (fun p hp r hr hd => by
          rw [Finset.mem_singleton.mp hp] at hd
          rcases prime_dvd_126 hr hd with rfl | rfl | rfl
          · exact h2S
          · exact h3S
          · exact h7S)
        (fun r hr => by
          have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
          split_ifs <;> omega)
        (fun r hr hd => by
          rcases prime_dvd_63 hr hd with rfl | rfl
          · exact h3S127
          · exact h7S127)
        (Finset.singleton_nonempty 509)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; norm_num)
        (by
          simp only [Finset.prod_singleton, hv127]
          rw [prod_single_two h2S127]
          norm_num)
      obtain ⟨q, hq, hqS⟩ := hres
      rwa [Finset.mem_singleton.mp hq] at hqS
    exact h1 ⟨S, hSprimes, h2S, h3S, h7S, h19S, h43S, h127S, Or.inr (Or.inr h509S), hclose_empty, hclose_nine⟩
  have hv7_3 : 3 ≤ v 7 := by have := (hSp 7 h7S).2; omega
  have hv43_3 : 3 ≤ v 43 := by have := (hSp 43 h43S).2; omega
  have hv127_3 : 3 ≤ v 127 := by have := (hSp 127 h127S).2; omega
  refine h2 ⟨S, hSprimes, h2S, h3S, h7S, h19S, h43S, h127S, ?_⟩
  intro T hTS a3 a7 a43 a127 ha3 ha7 ha43 ha127 hP
  set P := 3 ^ a3 * 7 ^ a7 * 43 ^ a43 * 127 ^ a127 * ∏ r ∈ T, r + 1
  set a : ℕ → ℕ := fun r =>
    if r = 3 then a3 else if r = 7 then a7 else if r = 43 then a43
    else if r = 127 then a127 else if r ∈ T then 1 else 0
  have hres := hclosed ∅ {P} a 1
    (Finset.empty_subset _) (by simp)
    (fun r hr => by
      have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
      dsimp only [a]
      split_ifs with h3e h7e h43e h127e
      · subst h3e; omega
      · subst h7e; omega
      · subst h43e; omega
      · subst h127e; omega
      · omega
      · omega)
    (fun r hr hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (by have := hr.two_le; omega))
    (Finset.singleton_nonempty P)
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hP)
    (by
      simp only [Finset.prod_singleton, Finset.prod_empty, Finset.sdiff_empty, one_mul]
      rw [prod_four_boosted h3S h7S h43S h127S hTS]
      omega)
  obtain ⟨q, hq, hqS⟩ := hres
  rwa [Finset.mem_singleton.mp hq] at hqS

end OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R1
