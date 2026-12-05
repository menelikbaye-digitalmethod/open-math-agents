import OMAStatements.S_mo_363834

/-!
# Sun's circular permutation conjecture: base cases |A| = 3, 4 and cyclic/non-cyclic split

Proves `OMA.S_mo_363834.main` unconditionally for `A.card = 3` (any `AddCommGroup`) and
`A.card = 4` (any finite `AddCommGroup` of odd order, via a 2-torsion-free pigeonhole argument
on the three cyclic orderings `(a, b, c, d)`, `(a, b, d, c)`, `(a, c, b, d)`).

Reduces the remaining `5 ≤ A.card` cases to `H1` (`IsAddCyclic G`) and `H2` (`¬ IsAddCyclic G`).
-/

namespace OMA.R_mo_363834_R1

open Classical

private lemma eq_of_two_nsmul_eq {G : Type} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {x y : G} (hxy : x + x = y + y) : x = y := by
  have h2 : 2 • (x - y) = 0 := by
    rw [two_nsmul]
    calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
      _ = 0 := by rw [hxy, sub_self]
  have hdvd2 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hdvdC : addOrderOf (x - y) ∣ Fintype.card G := addOrderOf_dvd_card
  have hdvd1 : addOrderOf (x - y) = 1 := by
    have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.mpr hodd
    have hg := Nat.dvd_gcd hdvd2 hdvdC
    rw [hcop.gcd_eq_one] at hg
    exact Nat.dvd_one.mp hg
  have h0 : addOrderOf (x - y) • (x - y) = 0 := addOrderOf_nsmul_eq_zero (x - y)
  rw [hdvd1, one_nsmul] at h0
  exact sub_eq_zero.mp h0

private lemma cancel_adj {G : Type} [AddCommGroup G] {x y z : G} (h : x + y = y + z) : x = z := by
  rw [add_comm y z] at h
  exact add_right_cancel h

private lemma finRotate_3 (i : Fin 3) :
    finRotate 3 i = match i with | 0 => 1 | 1 => 2 | 2 => 0 := by
  fin_cases i <;> decide

private lemma finRotate_4 (i : Fin 4) :
    finRotate 4 i = match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 := by
  fin_cases i <;> decide

private lemma cycle_inj_of_distinct {G : Type} [AddCommGroup G]
    {a b c d : G} (_hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d)
    (_hbc : b ≠ c) (hbd : b ≠ d) (_hcd : c ≠ d)
    (hop1 : a + b ≠ c + d) (hop2 : b + c ≠ d + a) :
    let v : Fin 4 → G := fun k => match k with | 0 => a | 1 => b | 2 => c | 3 => d
    Function.Injective (fun i : Fin 4 => v i + v (finRotate 4 i)) := by
  intro v i j hij
  simp only [finRotate_4] at hij
  fin_cases i <;> fin_cases j
  all_goals dsimp only [v] at hij
  · rfl
  · exact absurd (cancel_adj hij) hac
  · exact absurd hij hop1
  · exact absurd (cancel_adj hij.symm).symm hbd
  · exact absurd (cancel_adj hij.symm) hac
  · rfl
  · exact absurd (cancel_adj hij) hbd
  · exact absurd hij hop2
  · exact absurd hij.symm hop1
  · exact absurd (cancel_adj hij.symm) hbd
  · rfl
  · exact absurd (cancel_adj hij) hac.symm
  · exact absurd (cancel_adj hij).symm hbd
  · exact absurd hij.symm hop2
  · exact absurd (cancel_adj hij.symm) hac.symm
  · rfl

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → IsAddCyclic G →
    ∀ A : Finset G, 5 ≤ A.card →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → ¬ IsAddCyclic G →
    ∀ A : Finset G, 5 ≤ A.card →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

theorem main : H1 → H2 → type_of% @OMA.S_mo_363834.main := by
  intro h1 h2 G _ _ hodd A hcard
  rcases lt_or_ge A.card 5 with hlt | hge
  · interval_cases hc : A.card
    · obtain ⟨a, b, c, hab, hac, hbc, hA⟩ := Finset.card_eq_three.mp hc
      let v : Fin 3 → A := fun k => match k with
        | 0 => ⟨a, by rw [hA]; simp⟩
        | 1 => ⟨b, by rw [hA]; simp⟩
        | 2 => ⟨c, by rw [hA]; simp⟩
      have hv_inj : Function.Injective v := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [v, hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at hij ⊢
      have hv_surj : Function.Surjective v := by
        rintro ⟨x, hx⟩
        rw [hA] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      let f : Fin 3 ≃ A := Equiv.ofBijective v ⟨hv_inj, hv_surj⟩
      have hf_val : ∀ k : Fin 3, (f k : G) = match k with | 0 => a | 1 => b | 2 => c := fun k => by
        fin_cases k <;> rfl
      refine ⟨f, ?_⟩
      intro i j hij
      simp only [hf_val, finRotate_3] at hij
      fin_cases i <;> fin_cases j <;> dsimp only at hij
      · rfl
      · exact absurd (cancel_adj hij) hac
      · exact absurd (cancel_adj hij.symm) hbc.symm
      · exact absurd (cancel_adj hij.symm) hac
      · rfl
      · exact absurd (cancel_adj hij) hab.symm
      · exact absurd (cancel_adj hij) hbc.symm
      · exact absurd (cancel_adj hij.symm) hab.symm
      · rfl
    · rcases Finset.card_eq_succ.mp hc with ⟨a, s1, ha1, hA1, h1c⟩
      rcases Finset.card_eq_succ.mp h1c with ⟨b, s2, hb2, hA2, h2c⟩
      rcases Finset.card_eq_succ.mp h2c with ⟨c, s3, hc3', hA3, h3c⟩
      rcases Finset.card_eq_succ.mp h3c with ⟨d, s4, _, hA4, h4c⟩
      have hs4 : s4 = ∅ := Finset.card_eq_zero.mp h4c
      have hA : A = {a, b, c, d} := by rw [← hA1, ← hA2, ← hA3, ← hA4, hs4]; rfl
      have hab : a ≠ b := fun h => ha1 (by rw [← hA2, h]; simp)
      have hac : a ≠ c := fun h => ha1 (by rw [← hA2, ← hA3, h]; simp)
      have had : a ≠ d := fun h => ha1 (by rw [← hA2, ← hA3, ← hA4, h]; simp)
      have hbc : b ≠ c := fun h => hb2 (by rw [← hA3, h]; simp)
      have hbd : b ≠ d := fun h => hb2 (by rw [← hA3, ← hA4, h]; simp)
      have hcd : c ≠ d := fun h => hc3' (by rw [← hA4, h]; simp)
      have mk_equiv : ∀ x y z w : G,
          x ∈ A → y ∈ A → z ∈ A → w ∈ A →
          x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
          ∀ (hxy : x + y ≠ z + w) (hyz : y + z ≠ w + x),
          ∃ f : Fin 4 ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate 4 i) : G)) := by
        intro x y z w hx hy hz hw hxy' hxz' hxw' hyz' hyw' hzw' h1' h2'
        let v : Fin 4 → A := fun k => match k with
          | 0 => ⟨x, hx⟩ | 1 => ⟨y, hy⟩ | 2 => ⟨z, hz⟩ | 3 => ⟨w, hw⟩
        have hv_inj : Function.Injective v := by
          intro i j hij
          fin_cases i <;> fin_cases j <;>
            simp [v, hxy', hxy'.symm, hxz', hxz'.symm, hxw', hxw'.symm,
              hyz', hyz'.symm, hyw', hyw'.symm, hzw', hzw'.symm] at hij ⊢
        have hv_surj : Function.Surjective v := by
          rintro ⟨u, hu⟩
          have hAx : A = {x, y, z, w} := by
            have hcard4 : ({x, y, z, w} : Finset G).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hxy', hxz', hxw']),
                  Finset.card_insert_of_notMem (by simp [hyz', hyw']),
                  Finset.card_insert_of_notMem (by simp [hzw']), Finset.card_singleton]
            exact (Finset.eq_of_subset_of_card_le
              (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl|rfl|rfl|rfl <;> assumption)
              (by rw [hc, hcard4])).symm
          rw [hAx] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        let f : Fin 4 ≃ A := Equiv.ofBijective v ⟨hv_inj, hv_surj⟩
        have hf_val : ∀ k : Fin 4, (f k : G) = match k with | 0 => x | 1 => y | 2 => z | 3 => w :=
          fun k => by fin_cases k <;> rfl
        refine ⟨f, ?_⟩
        intro i j hij
        simp only [hf_val] at hij
        exact cycle_inj_of_distinct hxy' hxz' hxw' hyz' hyw' hzw' h1' h2' hij
      have haA : a ∈ A := by rw [hA]; simp
      have hbA : b ∈ A := by rw [hA]; simp
      have hcA : c ∈ A := by rw [hA]; simp
      have hdA : d ∈ A := by rw [hA]; simp
      by_cases h12 : a + b = c + d
      · refine mk_equiv a c b d haA hcA hbA hdA hac hab had hbc.symm hcd hbd ?_ ?_
        · intro h
          apply hbc
          apply eq_of_two_nsmul_eq hodd
          have hsum : (a + b) + (b + d) = (c + d) + (a + c) := by rw [h12, h]
          have hcancel : b + b + (a + d) = c + c + (a + d) := by
            calc b + b + (a + d) = (a + b) + (b + d) := by abel
              _ = (c + d) + (a + c) := hsum
              _ = c + c + (a + d) := by abel
          exact add_right_cancel hcancel
        · intro h
          apply hbd
          apply eq_of_two_nsmul_eq hodd
          have hsum : (a + b) + (c + b) = (c + d) + (d + a) := by rw [h12, h]
          have hcancel : b + b + (a + c) = d + d + (a + c) := by
            calc b + b + (a + c) = (a + b) + (c + b) := by abel
              _ = (c + d) + (d + a) := hsum
              _ = d + d + (a + c) := by abel
          exact add_right_cancel hcancel
      · by_cases hbc_da : b + c = d + a
        · exact mk_equiv a b d c haA hbA hdA hcA hab had hac hbd hbc hcd.symm
            (by rw [add_comm d c]; exact h12)
            (by
              intro h
              apply hcd
              apply eq_of_two_nsmul_eq hodd
              have hsum : (c + a) + (b + c) = (b + d) + (d + a) := by rw [h, hbc_da]
              have hcancel : c + c + (a + b) = d + d + (a + b) := by
                calc c + c + (a + b) = (c + a) + (b + c) := by abel
                  _ = (b + d) + (d + a) := hsum
                  _ = d + d + (a + b) := by abel
              exact add_right_cancel hcancel)
        · exact mk_equiv a b c d haA hbA hcA hdA hab hac had hbc hbd hcd h12 hbc_da
  · by_cases hcyc : IsAddCyclic G
    · exact h1 G hodd hcyc A hge
    · exact h2 G hodd hcyc A hge

end OMA.R_mo_363834_R1
