import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Base-case resolution, smooth cutoff, and square-sieve split for
`Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R3.H4.R3.H2.R1.H2.R1.H2.R1.H2`

We prove unconditionally inside this reduction:
* Base cases `k = 0` (`t = 2, n = 1`) and `k = 1` (`t = 400, n = 1599`).
* Small-prime elimination along `n = B! ^ (k + 1) * (u + 1) - 1` (`2 * k + 1 ≤ B`): every prime
  `p ≤ B` divides `n + 1`, so no prime `k + 1 < p ≤ B` divides any `n - i` (`i ≤ k`).
* Unconditional square-sieve exception bound in `ℕ` for primes `p > Q` dividing `n - i` to
  square power (`p ^ 2 ∣ n - i`), collapsing `padicValNat p (n - i)` to `1` on all surviving
  indices `u`.
* Automatic `Nat.log p (2 * n)` upper bound from `p ^ j ≤ 2 * (n % p ^ j)`.

The remaining `2 ≤ k` problem splits into two pure-`ℕ` subgoals:
* `H1`: provable medium-prime (`B < p ≤ Q`) carry-deficit bound `6 ^ d * E.card ≤ 160 * (k + 1) * 5 ^ d * T`.
* `H2`: open large-prime (`Q < p`) carry-existence density core, free of `padicValNat`, `Icc`,
  `filter`, `card`, and `Nat.log`.
-/

-- Credit: @deetilya

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private lemma one_le_carry_of_witness {p n j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hc : p ^ j ≤ 2 * (n % p ^ j)) :
    1 ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  apply card_pos.mpr
  refine ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, ?_⟩, hc⟩⟩
  exact Nat.le_log_of_pow_le hp.one_lt (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))

private lemma padicValNat_le_one_of_not_sq_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hnsq : ¬ p ^ 2 ∣ m) : padicValNat p m ≤ 1 := by
  rw [← Nat.factorization_def m hp]
  by_contra hgt
  exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr (by omega))

private lemma case_zero :
    ∃ t n : ℕ, n + 1 = t * Nat.factorial (0 + 1) ^ (0 + 1) ∧ 0 < n ∧
      ∀ p : ℕ, p.Prime → 0 + 1 < p → ∀ i ≤ 0, p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  refine ⟨2, 1, by simp, by omega, ?_⟩
  intro p hp _ i hi hd
  have hi0 : i = 0 := by omega
  subst hi0
  have hle := Nat.le_of_dvd (by omega) hd
  have hp2 := hp.two_le
  omega

private lemma eq_of_prime_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q) :
    p = q := by
  rcases hq.eq_one_or_self_of_dvd p hd with h1 | hq'
  · exact absurd h1 hp.ne_one
  · exact hq'

private lemma case_one :
    ∃ t n : ℕ, n + 1 = t * Nat.factorial (1 + 1) ^ (1 + 1) ∧ 1 < n ∧
      ∀ p : ℕ, p.Prime → 1 + 1 < p → ∀ i ≤ 1, p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  refine ⟨400, 1599, by simp [Nat.factorial], by omega, ?_⟩
  intro p hp hp2 i hi hd
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · change p ∣ 1599 at hd
    have hd' : p ∣ 3 * (13 * 41) := by simpa only [show (1599 : ℕ) = 3 * (13 * 41) by norm_num] using hd
    rcases hp.dvd_mul.mp hd' with h3 | h13_41
    · obtain rfl := eq_of_prime_dvd_prime hp (by norm_num) h3
      exact (padicValNat_le_one_of_not_sq_dvd hp (by norm_num) (by norm_num)).trans
        (one_le_carry_of_witness hp (j := 2) (by norm_num) (by norm_num))
    · rcases hp.dvd_mul.mp h13_41 with h13 | h41
      · obtain rfl := eq_of_prime_dvd_prime hp (by norm_num) h13
        exact (padicValNat_le_one_of_not_sq_dvd hp (by norm_num) (by norm_num)).trans
          (one_le_carry_of_witness hp (j := 3) (by norm_num) (by norm_num))
      · obtain rfl := eq_of_prime_dvd_prime hp (by norm_num) h41
        exact (padicValNat_le_one_of_not_sq_dvd hp (by norm_num) (by norm_num)).trans
          (one_le_carry_of_witness hp (j := 2) (by norm_num) (by norm_num))
  · change p ∣ 1598 at hd
    have hd' : p ∣ 2 * (17 * 47) := by simpa only [show (1598 : ℕ) = 2 * (17 * 47) by norm_num] using hd
    rcases hp.dvd_mul.mp hd' with h2 | h17_47
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · rcases hp.dvd_mul.mp h17_47 with h17 | h47
      · obtain rfl := eq_of_prime_dvd_prime hp (by norm_num) h17
        exact (padicValNat_le_one_of_not_sq_dvd hp (by norm_num) (by norm_num)).trans
          (one_le_carry_of_witness hp (j := 2) (by norm_num) (by norm_num))
      · obtain rfl := eq_of_prime_dvd_prime hp (by norm_num) h47
        exact (padicValNat_le_one_of_not_sq_dvd hp (by norm_num) (by norm_num)).trans
          (one_le_carry_of_witness hp (j := 2) (by norm_num) (by norm_num))

private lemma congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ i [MOD q])).card ≤ T / q + 1 := by
  classical
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

private lemma telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + T / (B + L) ≤ T / B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B + L + 1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T / d ^ 2 * d ≤ T / d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]
      exact Nat.div_mul_le_self _ _)
    have hp : 0 < B + L := by omega
    have ht : T / d ^ 2 + T / d ≤ T / (B + L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T / d ^ 2 * (B + L) + T / d * (B + L) := Nat.add_mul _ _ _
        _ ≤ T / d + T / d * (B + L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B + L ≤ d)).trans hc) _
        _ = T / d * d := by change _ = T / d * (B + L + 1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + (T / d ^ 2 + 1) + T / d ≤ T / B + (L + 1)
    omega

private lemma square_sieve {M T B k : ℕ} (hk : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M * T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B + j + 1).Prime then
      (range T).filter (fun t => M * (t + 1) ≡ i + 1 [MOD (B + j + 1) ^ 2])
    else ∅
  let bad := (range (k + 1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i j : ℕ) : (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      dsimp [hit]
      split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have bnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T / B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => bnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M * (t + 1) - 1 - i := by omega
    have hcut : p ≤ Nat.sqrt (M * T) :=
      Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p - (B + 1)
    have hj : B + j + 1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j, L]; omega
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩
    dsimp [hit]
    rw [hj, if_pos hp]
    apply mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1
    omega

private lemma exists_mul_five_pow_lt_six_pow (N : ℕ) : ∃ d : ℕ, N * 5 ^ d < 6 ^ d := by
  refine ⟨4 * N, ?_⟩
  have h1 : N < 2 ^ N := Nat.lt_two_pow_self
  have h2 : 2 * 5 ^ 4 ≤ 6 ^ 4 := by norm_num
  calc N * 5 ^ (4 * N) < 2 ^ N * 5 ^ (4 * N) :=
      Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = (2 * 5 ^ 4) ^ N := by rw [pow_mul, ← mul_pow]
    _ ≤ (6 ^ 4) ^ N := Nat.pow_le_pow_left h2 N
    _ = 6 ^ (4 * N) := by rw [← pow_mul]

/-- Medium-prime carry deficit bound for `B < p ≤ Q` along `M * (u + 1) - 1`. -/
def H1 : Prop :=
  ∀ k M B Q T d : ℕ, 2 ≤ k → k + 1 < M → 2 * k + 1 ≤ B → B ≤ Q → 1 < T →
    Q ^ (2 * d + 1) ≤ T → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    6 ^ d * ((range T).filter fun u =>
      let n := M * (u + 1) - 1
      ∃ p ∈ Ioc B Q, p.Prime ∧ ∃ i ≤ k,
        p ∣ n - i ∧
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card <
          padicValNat p (n - i)).card ≤
      160 * (k + 1) * 5 ^ d * T

/-- Large-prime carry existence at positive density along `B! ^ (k + 1) * (u + 1) - 1` (`2 ≤ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, 2 * k + 1 ≤ B ∧
    let M := B.factorial ^ (k + 1)
    ∃ C : ℕ, 2 ≤ C ∧ ∀ d A : ℕ, ∃ Q T : ℕ, B ≤ Q ∧ A ≤ Q ∧
      M * A ^ 2 + A + 2 ≤ T ∧ Q ^ (2 * d + 1) ≤ T ∧
      ∃ G : Finset ℕ, G ⊆ range T ∧ T ≤ C * G.card ∧
        ∀ u ∈ G, ∀ p : ℕ, p.Prime → Q < p → ∀ i ≤ k,
          p ∣ M * (u + 1) - 1 - i →
          ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (u + 1) - 1) % p ^ j)

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R3_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 k
  by_cases hk0 : k = 0
  · subst hk0; exact case_zero
  · by_cases hk1 : k = 1
    · subst hk1; exact case_one
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨B, hB, C, hC, hLarge⟩ := h2 k hk2
      let M := B.factorial ^ (k + 1)
      have hB_le_M : B ≤ M :=
        (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega : k + 1 ≠ 0) _)
      have hM_gt : k + 1 < M := by omega
      have hSmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := fun p hp hd =>
        hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)
      obtain ⟨d, hd⟩ := exists_mul_five_pow_lt_six_pow (4 * C * (160 * (k + 1)))
      let A := 12 * C * (k + 1)
      have hApos : 0 < A := by dsimp [A]; positivity
      obtain ⟨Q, T, hBQ, hAQ, hT, hPeriod, G, hGT, hGcard, hGood⟩ := hLarge d A
      have hTpos : 1 < T := by
        have hM1 : 1 ≤ M := by omega
        have hA1 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A hApos
        have : 1 ≤ M * A ^ 2 := Nat.mul_pos hM1 hA1
        omega
      let E := (range T).filter fun u =>
        let n := M * (u + 1) - 1
        ∃ p ∈ Ioc B Q, p.Prime ∧ ∃ i ≤ k,
          p ∣ n - i ∧
          ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card <
            padicValNat p (n - i)
      have hE_bound := h1 k M B Q T d hk2 hM_gt hB hBQ hTpos hPeriod hSmooth
      have hE_small : 4 * C * E.card < T := by
        have h1' : 4 * C * (6 ^ d * E.card) ≤ 4 * C * (160 * (k + 1) * 5 ^ d * T) :=
          Nat.mul_le_mul_left _ hE_bound
        have h2' : 4 * C * (160 * (k + 1) * 5 ^ d * T) =
            (4 * C * (160 * (k + 1)) * 5 ^ d) * T := by ring
        have h3' : (4 * C * (160 * (k + 1)) * 5 ^ d) * T < 6 ^ d * T :=
          Nat.mul_lt_mul_of_pos_right hd (by omega)
        have h4' : 6 ^ d * (4 * C * E.card) < 6 ^ d * T := by
          calc 6 ^ d * (4 * C * E.card) = 4 * C * (6 ^ d * E.card) := by ring
            _ ≤ _ := h1'
            _ = _ := h2'
            _ < _ := h3'
        exact Nat.lt_of_mul_lt_mul_left h4'
      obtain ⟨S, hScard, hSbad⟩ :=
        square_sieve (M := M) (T := T) (B := Q) (k := k) (by omega) hM_gt
          (fun p hp hpm => (hSmooth p hp hpm).trans hBQ)
      have hS_small : 4 * C * S.card ≤ T := by
        have hDiv : A * (T / Q) ≤ T :=
          (Nat.mul_le_mul_right (T / Q) hAQ).trans
            (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self T Q)
        have hSqrt : A * Nat.sqrt (M * T) ≤ T := by
          apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Nat.zero_le T)
          have hn : Nat.sqrt (M * T) ^ 2 ≤ M * T := by simpa [sq] using Nat.sqrt_le (M * T)
          calc (A * Nat.sqrt (M * T)) ^ 2 = A ^ 2 * Nat.sqrt (M * T) ^ 2 := by rw [mul_pow]
            _ ≤ A ^ 2 * (M * T) := Nat.mul_le_mul_left _ hn
            _ = (M * A ^ 2) * T := by ring
            _ ≤ T * T := Nat.mul_le_mul_right T
                ((Nat.le_add_right (M * A ^ 2) A).trans ((Nat.le_add_right _ 2).trans hT))
            _ = T ^ 2 := by rw [sq]
        have hSum : A * (T / Q + Nat.sqrt (M * T) + 1) ≤ 3 * T := by
          simp only [Nat.mul_add, Nat.mul_one]
          omega
        have hAS : A * S.card ≤ 3 * (k + 1) * T := by
          calc A * S.card ≤ A * ((k + 1) * (T / Q + Nat.sqrt (M * T) + 1)) :=
              Nat.mul_le_mul_left _ hScard
            _ = (k + 1) * (A * (T / Q + Nat.sqrt (M * T) + 1)) := by ring
            _ ≤ (k + 1) * (3 * T) := Nat.mul_le_mul_left _ hSum
            _ = 3 * (k + 1) * T := by ring
        have h3kpos : 0 < 3 * (k + 1) := by positivity
        have hmul : 3 * (k + 1) * (4 * C * S.card) ≤ 3 * (k + 1) * T := by
          calc 3 * (k + 1) * (4 * C * S.card) = A * S.card := by dsimp [A]; ring
            _ ≤ 3 * (k + 1) * T := hAS
        exact Nat.le_of_mul_le_mul_left hmul h3kpos
      have hES_lt_G : (E ∪ S).card < G.card := by
        have hU : (E ∪ S).card ≤ E.card + S.card := card_union_le E S
        have h4 : 4 * C * (E ∪ S).card < 2 * T := by
          calc 4 * C * (E ∪ S).card ≤ 4 * C * (E.card + S.card) := Nat.mul_le_mul_left _ hU
            _ = 4 * C * E.card + 4 * C * S.card := by ring
            _ < T + T := by omega
            _ = 2 * T := by ring
        have h2 : 2 * C * (E ∪ S).card < 2 * C * G.card := by
          calc 2 * C * (E ∪ S).card ≤ 4 * C * (E ∪ S).card :=
              Nat.mul_le_mul_right _ (by omega)
            _ < 2 * T := h4
            _ ≤ 2 * (C * G.card) := Nat.mul_le_mul_left 2 hGcard
            _ = 2 * C * G.card := by ring
        exact Nat.lt_of_mul_lt_mul_left h2
      obtain ⟨u, huG, huES⟩ := exists_mem_notMem_of_card_lt_card hES_lt_G
      have huE : u ∉ E := fun h => huES (mem_union_left S h)
      have huS : u ∉ S := fun h => huES (mem_union_right E h)
      have huT : u < T := mem_range.mp (hGT huG)
      let n := M * (u + 1) - 1
      have hM_mul : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
      have hn1 : n + 1 = M * (u + 1) := by dsimp [n]; omega
      have hfac_dvd : (k + 1).factorial ∣ B.factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hM_split : M =
          (B.factorial / (k + 1).factorial) ^ (k + 1) * (k + 1).factorial ^ (k + 1) := by
        dsimp [M]
        rw [← mul_pow, Nat.div_mul_cancel hfac_dvd]
      let t := (B.factorial / (k + 1).factorial) ^ (k + 1) * (u + 1)
      have htn : n + 1 = t * (k + 1).factorial ^ (k + 1) := by
        rw [hn1, hM_split]
        dsimp [t]
        ring
      have hkn : k < n := by dsimp [n]; omega
      refine ⟨t, n, htn, hkn, ?_⟩
      intro p hp hkp i hik hd
      by_cases hpB : p ≤ B
      · exfalso
        have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
        have hpM : p ∣ M := dvd_pow hpfac (by omega)
        have hpn1 : p ∣ n + 1 := hn1 ▸ dvd_mul_of_dvd_left hpM (u + 1)
        have hsum : (n - i) + (i + 1) = n + 1 := by omega
        have hpi : p ∣ i + 1 := (Nat.dvd_add_right hd).mp (hsum ▸ hpn1)
        have hle := Nat.le_of_dvd (by omega : 0 < i + 1) hpi
        omega
      · have hpB_gt : B < p := by omega
        by_cases hpQ : p ≤ Q
        · by_contra hlt
          have hlt' :
              ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card <
                padicValNat p (n - i) := by omega
          apply huE
          simp only [E, mem_filter]
          exact ⟨mem_range.mpr huT, p, mem_Ioc.mpr ⟨hpB_gt, hpQ⟩, hp, i, hik, hd, hlt'⟩
        · have hpQ_gt : Q < p := by omega
          have hnsq : ¬ p ^ 2 ∣ n - i := fun hsq =>
            huS (hSbad u huT i hik p hp hpQ_gt hsq)
          have hv1 : padicValNat p (n - i) ≤ 1 :=
            padicValNat_le_one_of_not_sq_dvd hp (by omega) hnsq
          obtain ⟨j, hj2, hjcarry⟩ := hGood u huG p hp hpQ_gt i hik hd
          exact hv1.trans (one_le_carry_of_witness hp (by omega) hjcarry)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1
