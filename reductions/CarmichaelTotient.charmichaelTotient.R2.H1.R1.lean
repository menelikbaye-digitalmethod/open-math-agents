import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2

-- Reduction CarmichaelTotient.charmichaelTotient.R2.H1.R1 of step CarmichaelTotient.charmichaelTotient.R2.H1
-- Credit: @tenfef

/-!
# Valuation-Free Mod-3-Barrier-Breaking Reduction of Case I (`v_2 = 2, v_3 = 2`)

Eliminates the valuation function `v : ℕ → ℕ`, unitary subsets `U`, cancellation factors `f`,
and exclusion clauses from `R2.H1`, reducing Case I to two pure finite prime-closure statements:
- `H1`: Mod-3-barrier-broken closure — seeded by `{2, 3, 7, 13, 43}` together with one prime in
  `{29, 53, 173}` (all `≡ 2 (mod 3)`, forced via Lemma G when `v 7 = 2`, `v 13 = 2`, or `v 43 = 2`).
- `H2`: High-exponent closure (`v 7, v 13, v 43 ≥ 3`) — unlocking exponent `2` simultaneously on
  `7`, `13`, and `43` in both the `∏ T + 1` and `6 * ∏ T + 1` rules.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1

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

lemma prod_three_boosted {S T : Finset ℕ} {a7 a13 a43 : ℕ}
    (h7 : 7 ∈ S) (h13 : 13 ∈ S) (h43 : 43 ∈ S) (hTS : T ⊆ S \ {7, 13, 43}) :
    (∏ r ∈ S, r ^ (if r = 7 then a7 else if r = 13 then a13 else if r = 43 then a43
        else if r ∈ T then 1 else 0)) =
      7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r := by
  classical
  set A : Finset ℕ := {7, 13, 43}
  have hAS : A ⊆ S := by
    intro r hr
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro r hrA hrT
    exact (Finset.mem_sdiff.mp (hTS hrT)).2 hrA
  have hAT : A ∪ T ⊆ S := Finset.union_subset hAS (Finset.Subset.trans hTS Finset.sdiff_subset)
  calc
    (∏ r ∈ S, r ^ (if r = 7 then a7 else if r = 13 then a13 else if r = 43 then a43
        else if r ∈ T then 1 else 0))
        = ∏ r ∈ A ∪ T, r ^ (if r = 7 then a7 else if r = 13 then a13 else if r = 43 then a43
            else if r ∈ T then 1 else 0) := by
          refine (Finset.prod_subset hAT ?_).symm
          intro r _ hrAT
          have hrA : r ∉ A := fun h => hrAT (Finset.mem_union_left T h)
          have hrT : r ∉ T := fun h => hrAT (Finset.mem_union_right A h)
          have h7ne : r ≠ 7 := fun h => hrA (by simp [A, h])
          have h13ne : r ≠ 13 := fun h => hrA (by simp [A, h])
          have h43ne : r ≠ 43 := fun h => hrA (by simp [A, h])
          simp [h7ne, h13ne, h43ne, hrT]
    _ = (∏ r ∈ A, r ^ (if r = 7 then a7 else if r = 13 then a13 else if r = 43 then a43
            else if r ∈ T then 1 else 0)) *
        (∏ r ∈ T, r ^ (if r = 7 then a7 else if r = 13 then a13 else if r = 43 then a43
            else if r ∈ T then 1 else 0)) := Finset.prod_union hdisj
    _ = (7 ^ a7 * 13 ^ a13 * 43 ^ a43) * ∏ r ∈ T, r := by
          congr 1
          · simp [A, mul_assoc]
          · refine Finset.prod_congr rfl fun r hrT => ?_
            have hrA : r ∉ A := (Finset.mem_sdiff.mp (hTS hrT)).2
            have h7ne : r ≠ 7 := fun h => hrA (by simp [A, h])
            have h13ne : r ≠ 13 := fun h => hrA (by simp [A, h])
            have h43ne : r ≠ 43 := fun h => hrA (by simp [A, h])
            simp [h7ne, h13ne, h43ne, hrT]

lemma prime_dvd_12 {r : ℕ} (hr : r.Prime) (hd : r ∣ 12) : r = 2 ∨ r = 3 := by
  have hd' : r ∣ 2 * (2 * 3) := hd
  rcases hr.dvd_mul.mp hd' with h2 | h6
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  · rcases hr.dvd_mul.mp h6 with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3)

lemma prime_dvd_21 {r : ℕ} (hr : r.Prime) (hd : r ∣ 21) : r = 3 ∨ r = 7 := by
  have hd' : r ∣ 3 * 7 := hd
  rcases hr.dvd_mul.mp hd' with h3 | h7
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h7)

lemma prime_dvd_42 {r : ℕ} (hr : r.Prime) (hd : r ∣ 42) : r = 2 ∨ r = 3 ∨ r = 7 := by
  have hd' : r ∣ 2 * 21 := hd
  rcases hr.dvd_mul.mp hd' with h2 | h21
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  · exact Or.inr (prime_dvd_21 hr h21)

/-- Mod-3-barrier-broken pure finite prime closure in Case I (`v_2 = 2, v_3 = 2`). -/
def H1 : Prop :=
  ¬ ∃ S : Finset ℕ,
    (∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ 3 ∈ S ∧ 7 ∈ S ∧ 13 ∈ S ∧ 43 ∈ S ∧
    (29 ∈ S ∨ 53 ∈ S ∨ 173 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S → (∏ r ∈ T, r + 1).Prime → ∏ r ∈ T, r + 1 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S → 3 ∉ T → (6 * ∏ r ∈ T, r + 1).Prime → 6 * ∏ r ∈ T, r + 1 ∈ S)

/-- High-exponent pure finite prime closure in Case I (`v_2 = 2, v_3 = 2, v_7, v_13, v_43 ≥ 3`). -/
def H2 : Prop :=
  ¬ ∃ S : Finset ℕ,
    (∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ 3 ∈ S ∧ 7 ∈ S ∧ 13 ∈ S ∧ 43 ∈ S ∧
    (∀ T : Finset ℕ, T ⊆ S \ {7, 13, 43} → ∀ a7 a13 a43 : ℕ, a7 ≤ 2 → a13 ≤ 2 → a43 ≤ 2 →
      (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r + 1).Prime →
      7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r + 1 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S \ {3, 7, 13, 43} → ∀ a7 a13 a43 : ℕ, a7 ≤ 2 → a13 ≤ 2 → a43 ≤ 2 →
      (6 * (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r) + 1).Prime →
      6 * (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r) + 1 ∈ S)

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R2.H1 := by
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
  have hclose_three : ∀ T : Finset ℕ, T ⊆ S → 3 ∉ T →
      (6 * ∏ r ∈ T, r + 1).Prime → 6 * ∏ r ∈ T, r + 1 ∈ S := by
    intro T hTS h3T hP
    set P := 6 * ∏ r ∈ T, r + 1
    have hTS3 : T ⊆ S \ {3} := by
      intro r hr
      exact Finset.mem_sdiff.mpr ⟨hTS hr, fun h => h3T (Finset.mem_singleton.mp h ▸ hr)⟩
    have hres := hclosed {3} {P} (fun r => if r ∈ T then 1 else 0) 1
      (Finset.singleton_subset_iff.mpr h3S)
      (fun p hp r hr hd => by
        rw [Finset.mem_singleton.mp hp] at hd
        have hle := Nat.le_of_dvd (by decide) hd
        have := hr.two_le
        have : r = 2 := by omega
        exact this ▸ h2S)
      (fun r hr => by
        have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
        split_ifs <;> omega)
      (fun r hr hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (by have := hr.two_le; omega))
      (Finset.singleton_nonempty P)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hP)
      (by
        simp only [Finset.prod_singleton, one_mul, hv3]
        rw [prod_ite_one hTS3]
        omega)
    obtain ⟨q, hq, hqS⟩ := hres
    rwa [Finset.mem_singleton.mp hq] at hqS
  have h7S : 7 ∈ S := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ S := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    simpa using hclose_empty {2, 3} hsub (by decide)
  have h13S : 13 ∈ S := by
    have hsub : ({2} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h2S
    simpa using hclose_three {2} hsub (by decide) (by decide)
  have h43S : 43 ∈ S := by
    have hsub : ({2, 3, 7} : Finset ℕ) ⊆ S := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    simpa using hclose_empty {2, 3, 7} hsub (by decide)
  by_cases hv7 : v 7 = 2
  · have h29S : 29 ∈ S := by
      have h2S7 : 2 ∈ S \ {7} := Finset.mem_sdiff.mpr ⟨h2S, by decide⟩
      have h3S7 : 3 ∈ S \ {7} := Finset.mem_sdiff.mpr ⟨h3S, by decide⟩
      have hres := hclosed {7} {29} (fun r => if r = 2 then 1 else 0) 3
        (Finset.singleton_subset_iff.mpr h7S)
        (fun p hp r hr hd => by
          rw [Finset.mem_singleton.mp hp] at hd
          rcases prime_dvd_12 hr (dvd_trans hd (by norm_num : 6 ∣ 12)) with rfl | rfl
          · exact h2S
          · exact h3S)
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
    exact h1 ⟨S, hSprimes, h2S, h3S, h7S, h13S, h43S, Or.inl h29S, hclose_empty, hclose_three⟩
  by_cases hv13 : v 13 = 2
  · have h53S : 53 ∈ S := by
      have h3S13 : 3 ∈ S \ {13} := Finset.mem_sdiff.mpr ⟨h3S, by decide⟩
      have hres := hclosed {13} {53} (fun _ => 0) 3
        (Finset.singleton_subset_iff.mpr h13S)
        (fun p hp r hr hd => by
          rw [Finset.mem_singleton.mp hp] at hd
          rcases prime_dvd_12 hr hd with rfl | rfl
          · exact h2S
          · exact h3S)
        (fun r hr => by have := (hSp r (Finset.mem_sdiff.mp hr).1).2; omega)
        (fun r hr hd => by
          have hreq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hd
          exact hreq ▸ h3S13)
        (Finset.singleton_nonempty 53)
        (fun q hq => by rw [Finset.mem_singleton.mp hq]; norm_num)
        (by simp [hv13])
      obtain ⟨q, hq, hqS⟩ := hres
      rwa [Finset.mem_singleton.mp hq] at hqS
    exact h1 ⟨S, hSprimes, h2S, h3S, h7S, h13S, h43S, Or.inr (Or.inl h53S), hclose_empty, hclose_three⟩
  by_cases hv43 : v 43 = 2
  · have h173S : 173 ∈ S := by
      have h2S43 : 2 ∈ S \ {43} := Finset.mem_sdiff.mpr ⟨h2S, by decide⟩
      have h3S43 : 3 ∈ S \ {43} := Finset.mem_sdiff.mpr ⟨h3S, by decide⟩
      have h7S43 : 7 ∈ S \ {43} := Finset.mem_sdiff.mpr ⟨h7S, by decide⟩
      have hres := hclosed {43} {173} (fun r => if r = 2 then 1 else 0) 21
        (Finset.singleton_subset_iff.mpr h43S)
        (fun p hp r hr hd => by
          rw [Finset.mem_singleton.mp hp] at hd
          rcases prime_dvd_42 hr hd with rfl | rfl | rfl
          · exact h2S
          · exact h3S
          · exact h7S)
        (fun r hr => by
          have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
          split_ifs <;> omega)
        (fun r hr hd => by
          rcases prime_dvd_21 hr hd with rfl | rfl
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
    exact h1 ⟨S, hSprimes, h2S, h3S, h7S, h13S, h43S, Or.inr (Or.inr h173S), hclose_empty, hclose_three⟩
  have hv7_3 : 3 ≤ v 7 := by have := (hSp 7 h7S).2; omega
  have hv13_3 : 3 ≤ v 13 := by have := (hSp 13 h13S).2; omega
  have hv43_3 : 3 ≤ v 43 := by have := (hSp 43 h43S).2; omega
  refine h2 ⟨S, hSprimes, h2S, h3S, h7S, h13S, h43S, ?_, ?_⟩
  · intro T hTS a7 a13 a43 ha7 ha13 ha43 hP
    set P := 7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r + 1
    set a : ℕ → ℕ := fun r =>
      if r = 7 then a7 else if r = 13 then a13 else if r = 43 then a43
      else if r ∈ T then 1 else 0
    have hres := hclosed ∅ {P} a 1
      (Finset.empty_subset _) (by simp)
      (fun r hr => by
        have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
        dsimp only [a]
        split_ifs with h7e h13e h43e
        · subst h7e; omega
        · subst h13e; omega
        · subst h43e; omega
        · omega
        · omega)
      (fun r hr hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (by have := hr.two_le; omega))
      (Finset.singleton_nonempty P)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hP)
      (by
        simp only [Finset.prod_singleton, Finset.prod_empty, Finset.sdiff_empty, one_mul]
        rw [prod_three_boosted h7S h13S h43S hTS]
        omega)
    obtain ⟨q, hq, hqS⟩ := hres
    rwa [Finset.mem_singleton.mp hq] at hqS
  · intro T hTS a7 a13 a43 ha7 ha13 ha43 hP
    set P := 6 * (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r) + 1
    set a : ℕ → ℕ := fun r =>
      if r = 7 then a7 else if r = 13 then a13 else if r = 43 then a43
      else if r ∈ T then 1 else 0
    have h7S3 : 7 ∈ S \ {3} := Finset.mem_sdiff.mpr ⟨h7S, by decide⟩
    have h13S3 : 13 ∈ S \ {3} := Finset.mem_sdiff.mpr ⟨h13S, by decide⟩
    have h43S3 : 43 ∈ S \ {3} := Finset.mem_sdiff.mpr ⟨h43S, by decide⟩
    have hTS3 : T ⊆ (S \ {3}) \ {7, 13, 43} := by
      intro r hr
      have hm := Finset.mem_sdiff.mp (hTS hr)
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      tauto
    have hres := hclosed {3} {P} a 1
      (Finset.singleton_subset_iff.mpr h3S)
      (fun p hp r hr hd => by
        rw [Finset.mem_singleton.mp hp] at hd
        have hle := Nat.le_of_dvd (by decide) hd
        have := hr.two_le
        have : r = 2 := by omega
        exact this ▸ h2S)
      (fun r hr => by
        have hv2r := (hSp r (Finset.mem_sdiff.mp hr).1).2
        dsimp only [a]
        split_ifs with h7e h13e h43e
        · subst h7e; omega
        · subst h13e; omega
        · subst h43e; omega
        · omega
        · omega)
      (fun r hr hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (by have := hr.two_le; omega))
      (Finset.singleton_nonempty P)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hP)
      (by
        simp only [Finset.prod_singleton, one_mul, hv3]
        rw [prod_three_boosted h7S3 h13S3 h43S3 hTS3]
        omega)
    obtain ⟨q, hq, hqS⟩ := hres
    rwa [Finset.mem_singleton.mp hq] at hqS

end OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1
