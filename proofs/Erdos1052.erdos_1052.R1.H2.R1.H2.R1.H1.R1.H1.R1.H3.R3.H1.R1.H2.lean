import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1

/-!
# The index-ten direct-prime case of Erdős 1052

The prime 45592577 divides the tenth Fermat number. It must repeat, since a
single copy would force its successor's divisor 23 into the unitary-perfect
number. This reserves one of the ten slots beyond the prime cutoff. The
remaining slots and the parent's index-ten sieve bound the reciprocal Euler
product. Applying the parent's necessary inequality, with the discount for
40961 whenever it is present, contradicts both resulting rational bounds.

The index-ten sieve, cardinality bound, product majorant and necessary
inequality are imported from #57115, including the work credited there to
rodolfoquint, 596050, thematthewdunlop-cpu, drdedge and sanchan.
-/

namespace DirectExceptional

private def factor (z : ℕ) : ℚ := (z : ℚ) / ((z : ℚ) - 1)

private theorem factor_anti {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    factor b ≤ factor a := by
  have h₁ : (1 : ℚ) < a := by exact_mod_cast ha
  have h₂ : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold factor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith only [h₂]

/-- The forced Fermat factor uses one of the ten slots. On the other nine,
each prime outside the candidate set contributes at most the cutoff factor. -/
private theorem envelope (S Q : Finset ℕ) (hc : S.card ≤ 10) (hx : 45592577 ∈ S)
    (hcQ : Q.card ≤ 9) (hQ : ∀ q ∈ Q, 2 ≤ q ∧ q ≤ 280000)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ Q) :
    (∏ z ∈ S, factor z) ≤ factor 45592577 *
      ((∏ q ∈ Q, factor q) * factor 280000 ^ (9 - Q.card)) := by
  have hc' : (S.erase 45592577).card ≤ 9 := by
    rw [Finset.card_erase_of_mem hx]
    omega
  have bound := Erdos1052DirectEnvelope.product_majorant
    (S.erase 45592577) Q factor factor (factor 280000) 9 hc' hcQ
    (by norm_num [factor]) (fun z hz => by
      have hz' := Finset.mem_of_mem_erase hz
      have h : 2 ≤ z := by
        by_cases hlt : z < 280000
        · exact (hQ z (cover z hz' hlt)).1
        · omega
      have h' : (2 : ℚ) ≤ z := by exact_mod_cast h
      exact div_nonneg (by positivity) (by linarith))
    (fun _ _ _ => le_rfl)
    (fun z hz hnot => factor_anti (by decide) (by
      by_contra! hlt
      exact hnot (cover z (Finset.mem_of_mem_erase hz) hlt)))
    (fun q hq => factor_anti (by have := (hQ q hq).1; omega) (hQ q hq).2)
  rw [← Finset.mul_prod_erase S factor hx]
  exact mul_le_mul_of_nonneg_left bound (by norm_num [factor])

theorem rate_present (S : Finset ℕ) (hc : S.card ≤ 10) (hx : 45592577 ∈ S)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ ({12289,40961,86017,147457,184321} : Finset ℕ))
    (_hp : 40961 ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z : ℚ)/(z-1))-1) - (c/40961 - 2/(3*(40961:ℚ)-2)) < 176/1000000 := by
  intro c
  let Q : Finset ℕ := {12289,40961,86017,147457,184321}
  have h := envelope S Q hc hx (by decide) (by
    intro q hq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) cover
  exact lt_of_le_of_lt
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (by norm_num [c] : 0 ≤ c))
      (c/40961 - 2/(3*(40961:ℚ)-2))) (by dsimp only [Q, c, factor]; decide +kernel)

theorem rate_absent (S : Finset ℕ) (hc : S.card ≤ 10) (hx : 45592577 ∈ S)
    (cover : ∀ z ∈ S, z < 280000 → z ∈ ({12289,40961,86017,147457,184321} : Finset ℕ))
    (hp : 40961 ∉ S) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z : ℚ)/(z-1))-1) < 176/1000000 := by
  intro c
  let Q : Finset ℕ := {12289,86017,147457,184321}
  have h := envelope S Q hc hx (by decide) (by
    intro q hq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide) (by
    intro z hz hl
    have hm := cover z hz hl
    have hne : z ≠ 40961 := fun he => hp (he ▸ hz)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simpa only [Q, Finset.mem_insert, Finset.mem_singleton] using hm.imp_right (Or.resolve_left · hne))
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (by norm_num [c] : 0 ≤ c)) (by dsimp only [Q, c, factor]; decide +kernel)

end DirectExceptional

open Finset DirectExceptional
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem exceptional_fermat_prime : Nat.Prime 45592577 := by norm_num

/-- A simple copy would force 23 to divide the unitary-perfect number. -/
private theorem exceptional_fermat_repeated {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (evenN : 2 ∣ n) (floor : ∀ z ∈ S, 2100 ≤ z)
    (h23 : ¬23 ∣ n) (ha : padicValNat 2 n = 1024*u) (hu : Odd u) :
    45592577 ∈ S := by
  have powDvd := Odd.nat_add_dvd_pow_add_pow (2^1024 : ℕ) 1 hu
  rw [one_pow, ← pow_mul, ← ha] at powDvd
  have base : 45592577 ∣ 2^(padicValNat 2 n)+1 :=
    (by decide +kernel : 45592577 ∣ (2:ℕ)^1024+1).trans powDvd
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS evenN
  obtain ⟨adj,seed,_⟩ := facts hP hK E
  by_contra out
  have pIn := seed 45592577 exceptional_fermat_prime (by decide) out base
  have qIn := adj 23 (by norm_num) (by decide) (big_notMem floor (by decide)) 45592577 pIn (by decide)
  exact h23 ((hmem 23).mp qIn).2.2.1

private theorem lower_threshold (p q : Prop) [Decidable p] [Decidable q] :
    (176 : ℚ)/1000000 ≤ (if p then (if q then 176 else 361) else if q then 239 else 424)/1000000 := by
  split_ifs <;> norm_num

set_option maxHeartbeats 1200000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS adm fat _ h3 h5 h7 h19 _ _ _ h31 small
    h223 h991 h1783 ha _ _ h12289 pure _ u hu hodd _
  exfalso
  have hprime := fun z (hz : z ∈ S) => ((hS z).mp hz).1
  have floor := adm_ge_2100 (fun z hz => ⟨hprime z hz,(adm z hz).1,(adm z hz).2⟩) fat
  have hcard := Erdos1052HighCardinality.thick_card_ten hn hS adm fat h3 h5 h7 h19 h31
    small h223 h991 h1783 ha
  have hcover (z : ℕ) (hz : z ∈ S) (lt : z < 280000) :
      z ∈ ({12289,40961,86017,147457,184321} : Finset ℕ) :=
    DirectSeedIndices.seed_t10_of_eq (hprime z hz) (floor z hz) lt hodd
      (show padicValNat 2 n = 2^10*u by simpa using hu) (pure z hz lt)
  have hfloor (z : ℕ) (hz : z ∈ S) : 7000 ≤ z := by
    by_cases h : z < 280000
    · have choice := hcover z hz h
      simp only [Finset.mem_insert, Finset.mem_singleton] at choice
      clear * - choice
      omega
    · exact (by decide : 7000 ≤ 280000).trans (Nat.le_of_not_gt h)
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  have h23 : ¬23 ∣ n := by
    intro h
    have bad := small 23 (by norm_num) h (by decide)
    norm_num at bad
  have hlarge := exceptional_fermat_repeated hn hS h2 floor h23 hu hodd
  have incl2 : ({12289,45592577} : Finset ℕ) ⊆ S := by
    exact Finset.insert_subset h12289 (Finset.singleton_subset_iff.mpr hlarge)
  have htwo : 2 ≤ S.card :=
    (by decide : 2 ≤ ({12289,45592577} : Finset ℕ).card).trans (Finset.card_le_card incl2)
  by_cases h40961 : 40961 ∈ S
  · have lo := KernelRestriction.necessary (L:=7000) (B:={40961}) hn hS adm fat h3 h5 h7 h19 h31
      small h223 h991 h1783 ha htwo (Or.inr rfl) hfloor
      (Finset.singleton_subset_iff.mpr h40961) (by intro r hr; obtain rfl := Finset.mem_singleton.mp hr; decide)
    have hi := rate_present S hcard hlarge hcover h40961
    apply (not_lt_of_ge hi.le)
    simpa only [Finset.sum_singleton, Nat.cast_ofNat] using
      (lower_threshold (7927 ∣ n ∧ ¬7927^2 ∣ n) (8191 ∣ n ∧ ¬8191^2 ∣ n)).trans_lt lo
  · have lo := KernelRestriction.necessary (L:=7000) (B:=∅) hn hS adm fat h3 h5 h7 h19 h31
      small h223 h991 h1783 ha htwo (Or.inr rfl) hfloor (Finset.empty_subset _) (by simp)
    have hi := rate_absent S hcard hlarge hcover h40961
    apply (not_lt_of_ge hi.le)
    simpa only [Finset.sum_empty, sub_zero] using
      (lower_threshold (7927 ∣ n ∧ ¬7927^2 ∣ n) (8191 ∣ n ∧ ¬8191^2 ∣ n)).trans_lt lo
