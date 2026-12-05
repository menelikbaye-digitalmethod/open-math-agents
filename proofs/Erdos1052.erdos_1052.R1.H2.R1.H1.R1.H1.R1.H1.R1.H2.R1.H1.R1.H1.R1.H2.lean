import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! Bound the product over terminal primes by separating the Mersenne terminals
from the terminals which consume a unit of the valuation at three. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (mersenne_bound two_pow_of_no_odd_prime B_anti)

private lemma smallTerminal (p : Fin 47) (hp : (p : ℕ).Prime) (h : 3 ∣ (p : ℕ) + 1) :
    (p : ℕ) ∈ ({2, 5, 11, 17, 23, 29, 41} : Finset ℕ) := by
  revert hp h
  revert p
  decide

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro Q good bal ledger h5 h11 h17
  let L := Q.filter fun p => ∀ r ∈ Q, ¬r ∣ p+1
  let M := L.filter fun p => ¬3 ∣ p+1
  let T := L.filter fun p => 3 ∣ p+1
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  have lq : L ⊆ Q := filter_subset _ _
  have mq : M ⊆ Q := fun _ h => lq (mem_filter.mp h).1
  have tq : T ⊆ Q := fun _ h => lq (mem_filter.mp h).1
  have oddFactors {p r : ℕ} (hp : p ∈ L) (hr : r.Prime) (hne : r ≠ 2)
      (hd : r ∣ p+1) : r = 3 := by
    have h := (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) (lq hp))).mul_left
      (2^((∑ x ∈ Q, (x+1).factorization 2)+7)+1)
    rw [bal] at h
    rcases hr.dvd_mul.mp h with hu | hq
    · rcases hr.dvd_mul.mp hu with htwo | hthree
      · exact (hne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow htwo))).elim
      · change r ∣ 3^5 at hthree
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow hthree)
    · obtain ⟨x,hx,hdx⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hq
      have eqx := (Nat.prime_dvd_prime_iff_eq hr (good x hx).1).mp hdx
      exact ((mem_filter.mp hp).2 r (eqx ▸ hx) hd).elim
  have hm : ∀ p ∈ M, ∃ k, p+1 = 2^k := by
    intro p hp
    obtain ⟨hL,h3⟩ := mem_filter.mp hp
    exact two_pow_of_no_odd_prime fun r hr hr2 hd =>
      h3 ((oddFactors hL hr hr2 hd) ▸ hd)
  let β := fun p : ℕ => if p = 3 then (1 : ℚ) else B p
  have hbeq (p : ℕ) (hp : p ∈ M) : β p = B p := by
    have hn := (good p (mq hp)).2
    have h3 : p ≠ 3 := by intro e; subst p; exact hn (by decide)
    simp [β,h3]
  have weightpos (p : ℕ) (hp : p ∈ Q) : 0 < B p := by
    have h2 : (2 : ℚ) ≤ p := by exact_mod_cast (good p hp).1.two_le
    exact div_pos (by linarith) (by linarith)
  have hM := mersenne_bound β M (fun p hp => (good p (mq hp)).1) hm
    (fun p hp => by rw [hbeq p hp]; exact ⟨weightpos p (mq hp), le_rfl⟩)
    (by norm_num [β,B])
  have hM' : ∏ p ∈ M, B p ≤ (3 : ℚ)/2 := by
    rw [← prod_congr rfl hbeq]
    apply hM.trans
    norm_num [β,B]
  have large (p : ℕ) (hp : p ∈ T) : 47 ≤ p := by
    by_contra! h
    obtain ⟨hL,h3⟩ := mem_filter.mp hp
    obtain ⟨hpr,hn⟩ := good p (tq hp)
    have hc := smallTerminal ⟨p,h⟩ hpr h3
    change p ∈ _ at hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn (by decide)
    · exact h5 (tq hp)
    · exact h11 (tq hp)
    · exact h17 (tq hp)
    · exact hn (by decide)
    · have hh := oddFactors hL (by decide : Nat.Prime 5) (by decide) (by decide)
      omega
    · have hh := oddFactors hL (by decide : Nat.Prime 7) (by decide) (by decide)
      omega
  have hcard : T.card ≤ 4 := calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, (p+1).factorization 3 := by
      apply sum_le_sum
      intro p hp
      exact ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization (by omega : p+1 ≠ 0)).mp (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ Q, (p+1).factorization 3 := sum_le_sum_of_subset_of_nonneg tq (by intros; exact Nat.zero_le _)
    _ = 4 := ledger
  have hT : ∏ p ∈ T, B p ≤ ((48 : ℚ)/46)^4 := calc
    _ ≤ ∏ _p ∈ T, ((48 : ℚ)/46) := prod_le_prod
      (fun p hp => (weightpos p (tq hp)).le)
      (fun p hp => (B_anti (by decide : 2 ≤ 47) (large p hp)).trans (by norm_num))
    _ = ((48 : ℚ)/46)^T.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcard
  have htotal : ∏ p ∈ L, B p ≤ (9 : ℚ)/5 := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun p => 3 ∣ p+1) B
    change (∏ p ∈ T, B p) * (∏ p ∈ M, B p) = _ at hsplit
    rw [← hsplit]
    exact (mul_le_mul hT hM' (Finset.prod_nonneg (fun p hp => (weightpos p (mq hp)).le)) (by norm_num)).trans (by norm_num)
  have transferred : ((∏ p ∈ L, B p : ℚ) : ℝ) ≤ (((9 : ℚ)/5 : ℚ) : ℝ) := by
    exact_mod_cast htotal
  simpa only [L, B, Rat.cast_prod, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using transferred
