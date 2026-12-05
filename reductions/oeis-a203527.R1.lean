import OMAStatements.S_oeis_a203527

/-!
# Prime-power counts for the nonprime pair-sum product

Write M for the largest of the first n nonprimes. When M < 2p, reflection
x ↦ 2p-x partitions the possible values into p classes. Every repeated
class contributes a pair with sum 2p. This supplies the entire p-part of
the superfactorial. The remaining prime valuations are expressed as finite
counts of pairs modulo prime powers. Only the first power contributes when
p² > 2M.
-/

namespace OMA.R_oeis_a203527_R1
open OMA.S_oeis_a203527 Finset

def H1 : Prop := ∀ n p : ℕ, 1 ≤ n → p.Prime → p < n → 2*p ≤ c (n-1) →
  2*c (n-1) < p^2 →
  ∑ j ∈ range n, j/p ≤ ∑ j ∈ range n, ((range j).filter fun i => p ∣ c i + c j).card

def H2 : Prop := ∀ n p : ℕ, 1 ≤ n → p.Prime → p < n → 2*p ≤ c (n-1) →
  p^2 ≤ 2*c (n-1) →
  let E := Ico 1 (Nat.log p (2*c (n-1))+1)
  ∑ j ∈ range n, ∑ e ∈ E, j/p^e ≤
    ∑ j ∈ range n, ∑ e ∈ E, ((range j).filter fun i => p^e ∣ c i + c j).card

lemma nonprimes_infinite : (Set.ofPred fun k : ℕ => 0 < k ∧ ¬ k.Prime).Infinite := by
  let g (k : ℕ) := 2*(k+2)
  have inj : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨k,rfl⟩
  exact ⟨by dsimp [g]; omega, Nat.not_prime_mul (by decide) (by omega)⟩

lemma increasing : StrictMono c := Nat.nth_strictMono nonprimes_infinite

lemma term_pos (j : ℕ) : 0 < c j := (Nat.nth_mem_of_infinite nonprimes_infinite j).1

lemma last_bound (n : ℕ) (hn : 1 ≤ n) : n ≤ c (n-1) := by
  have h (j : ℕ) : j+1 ≤ c j := by
    induction j with
    | zero => exact term_pos 0
    | succ j ih => exact (Nat.succ_le_succ ih).trans (increasing (Nat.lt_succ_self j))
  simpa [Nat.sub_add_cancel hn] using h (n-1)

lemma row_ne (j : ℕ) : (∏ i ∈ range j, (c i+c j)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have := term_pos i
  omega

lemma numerator_rows (n p : ℕ) : (a n).factorization p =
    ∑ j ∈ range n, (∏ i ∈ range j, (c i+c j)).factorization p :=
  Nat.factorization_prod_apply (fun j _ => row_ne j)

lemma factorial_layers {n p B : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hb : B ≠ 0)
    (hmax : ∀ j < n, j < p^B) :
    (sf (n-1)).factorization p = ∑ j ∈ range n, ∑ e ∈ Ico 1 B, j/p^e := by
  rw [sf, Nat.sub_add_cancel hn, Nat.factorization_prod_apply (fun j _ => j.factorial_ne_zero)]
  exact sum_congr rfl fun j hj => Nat.factorization_factorial hp
    (Nat.log_lt_of_lt_pow' hb (hmax j (mem_range.mp hj)))

lemma numerator_layers {n p B : ℕ} (hp : p.Prime) (hmax : 2*c (n-1) < p^B) :
    (a n).factorization p =
      ∑ j ∈ range n, ∑ e ∈ Ico 1 B, ((range j).filter fun i => p^e ∣ c i+c j).card := by
  rw [numerator_rows]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have last := increasing.monotone (show j ≤ n-1 by omega)
  rw [Nat.factorization_prod_apply (fun i _ =>
    (Nat.add_pos_left (term_pos i) _).ne')]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have earlier := increasing (mem_range.mp hi)
  rw [Nat.factorization_eq_card_pow_dvd_of_lt (b := B) hp (Nat.add_pos_left (term_pos i) _)
    (by omega), Finset.card_filter]

lemma thin_factorial {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hthin : n ≤ 2*p) :
    (sf (n-1)).factorization p = n-p := by
  have hpp : 2*p ≤ p^2 := by simpa [pow_two] using Nat.mul_le_mul_right p hp.two_le
  rw [factorial_layers hn hp (B := 2) (by decide) (fun j hj => by omega)]
  simp only [show Ico 1 2 = {1} by decide, sum_singleton, pow_one]
  calc
    _ = ∑ j ∈ range n, (if p ≤ j then 1 else 0) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      split_ifs with e
      · exact Nat.div_eq_of_lt_le (by simpa using e) (by omega)
      · exact Nat.div_eq_of_lt (by omega)
    _ = n-p := by
      rw [← Finset.card_filter]
      have eq : (range n).filter (fun j => p ≤ j) = Ico p n := by
        ext j
        simp [and_comm]
      simp [eq]

lemma reflected_rows {n p : ℕ} (hp : p.Prime) (small : c (n-1) < 2*p) :
    n-p ≤ (a n).factorization p := by
  classical
  let paired (j : ℕ) : Prop := ∃ i < j, c i + c j = 2*p
  let key (j : ℕ) := min (c j) (2*p - c j)
  have bounds {j : ℕ} (hj : j ∈ range n) : 0 < c j ∧ c j < 2*p :=
    ⟨term_pos j, lt_of_le_of_lt (increasing.monotone (by have := mem_range.mp hj; omega)) small⟩
  have few : ((range n).filter fun j => ¬ paired j).card ≤ (Icc 1 p).card := by
    apply Finset.card_le_card_of_injOn key
    · intro j hj
      have ⟨hpos,hlt⟩ := bounds (mem_filter.mp hj).1
      apply mem_Icc.mpr
      dsimp [key]
      omega
    · intro i hi j hj he
      obtain ⟨hin,hi'⟩ := mem_filter.mp hi
      obtain ⟨hjn,hj'⟩ := mem_filter.mp hj
      have ⟨_,hci⟩ := bounds hin
      have ⟨_,hcj⟩ := bounds hjn
      dsimp [key] at he
      have same : c i = c j ∨ c i + c j = 2*p := by omega
      rcases same with eq | eq
      · exact increasing.injective eq
      · rcases lt_trichotomy i j with h | h | h
        · exact (hj' ⟨i,h,eq⟩).elim
        · exact h
        · exact (hi' ⟨j,h,by omega⟩).elim
  have split := (range n).card_filter_add_card_filter_not paired
  have enough : n-p ≤ ((range n).filter paired).card := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel, card_range] at few split
    omega
  apply enough.trans
  rw [Finset.card_filter, numerator_rows]
  refine sum_le_sum fun j _ => ?_
  split_ifs with hit
  · obtain ⟨i,hi,eq⟩ := hit
    apply hp.factorization_pos_of_dvd (row_ne j)
    refine dvd_trans (b := c i + c j) ?_
      (Finset.dvd_prod_of_mem (fun t => c t+c j) (mem_range.mpr hi))
    rw [eq]
    exact dvd_mul_left ..
  · exact Nat.zero_le _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a203527.main := by
  intro h₁ h₂ n hn
  apply (Nat.factorization_le_iff_dvd (by
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => j.factorial_ne_zero)) (by
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => row_ne j))).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  by_cases hpn : n ≤ p
  · rw [thin_factorial hn hp (by omega)]
    omega
  have largest := last_bound n hn
  by_cases hM : c (n-1) < 2*p
  · rw [thin_factorial hn hp (by omega)]
    exact reflected_rows hp hM
  by_cases one : 2*c (n-1) < p^2
  · rw [factorial_layers hn hp (B := 2) (by decide) (fun j hj => by omega),
      numerator_layers hp one]
    simpa only [show Ico 1 2 = {1} by decide, sum_singleton, pow_one] using
      h₁ n p hn hp (by omega) (by omega) one
  · have cutoff : 2*c (n-1) < p^(Nat.log p (2*c (n-1))+1) :=
      Nat.lt_pow_succ_log_self hp.one_lt _
    rw [factorial_layers hn hp (B := Nat.log p (2*c (n-1))+1) (by omega)
        (fun j hj => by omega), numerator_layers hp cutoff]
    exact h₂ n p hn hp (by omega) (by omega) (by omega)

end OMA.R_oeis_a203527_R1
