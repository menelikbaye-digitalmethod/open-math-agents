import FormalConjectures.ErdosProblems.«396»
import Mathlib

/-! The medium primes are controlled with full valuations up to a growing
power cutoff. The large-prime square sieve of ChristFollower873461 (R2) can
therefore be used only above that cutoff. The small-prime modulus is a
factorial times a primorial, as in notes #213507 and #213515. -/

namespace OMA.R_Erdos396_erdos_396_R6

open Finset Nat
open scoped BigOperators Classical

private def endpoint (M t : ℕ) : ℕ := M * (t + 1) - 1

/-- One congruence can hit at most once in each full block of length q. -/
theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M*(t+1) ≡ i [MOD q])).card ≤ T/q + 1 := by
  classical
  rw [← card_range (T/q + 1)]
  apply card_le_card_of_injOn (fun t => t/q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t/q = u/q at heq
    rw [heq, hmod] at ht'
    omega

theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + T/(B+L) ≤ T/B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B+L+1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T/d^2*d ≤ T/d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B+L := by omega
    have ht : T/d^2 + T/d ≤ T/(B+L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T/d^2*(B+L) + T/d*(B+L) := Nat.add_mul _ _ _
        _ ≤ T/d + T/d*(B+L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B+L ≤ d)).trans hc) _
        _ = T/d*d := by change _ = T/d*(B+L+1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B+j+1)^2 + 1)) + (T/d^2 + 1) + T/d ≤ T/B + (L+1)
    omega

/-- Finite union bound over the large prime square divisors of the window. -/
theorem square_sieve {M T B k : ℕ} (hk : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k+1)*(T/B + Nat.sqrt (M*T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p^2 ∣ M*(t+1)-1-i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M*T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B+j+1).Prime then
      (range T).filter (fun t => M*(t+1) ≡ i+1 [MOD (B+j+1)^2])
    else ∅
  let bad := (range (k+1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i j : ℕ) : (hit i j).card ≤ T/(B+j+1)^2 + 1 := by
      dsimp [hit]; split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have bnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T/B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => bnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M*(t+1)-1-i := by omega
    have hcut : p ≤ Nat.sqrt (M*T) := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p-(B+1)
    have hj : B+j+1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j,L]; omega
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩
    dsimp [hit]; rw [hj, if_pos hp]
    apply mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1; omega

/-- A `-1` residue with one extra `p` beyond the factorial's valuation fixes
the entire window's `p` contribution to that of `(k+1)!`. -/
theorem exact_window_factorization {n k p : ℕ} (hp : p.Prime) (large : k < n)
    (residue : p^(((k+1).factorial).factorization p+1) ∣ n+1) :
    (n.descFactorial (k+1)).factorization p = ((k+1).factorial).factorization p := by
  rw [descFactorial_eq_prod_range, factorial_eq_prod_range_add_one,
    factorization_prod_apply (fun i hi => by have := mem_range.mp hi; omega),
    factorization_prod_apply (fun i _ => by omega)]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by have := mem_range.mp hi; omega
  have nonzero : n-i ≠ 0 := by omega
  let v := (i+1).factorization p
  have demand : v ≤ ((k+1).factorial).factorization p :=
    factorization_le_factorization_of_dvd_right (dvd_factorial (by omega) (by omega))
      (by omega) (factorial_ne_zero _)
  have stable : p^(v+1) ∣ n+1 := (pow_dvd_pow _ (by omega)).trans residue
  have rightLow : p^v ∣ i+1 :=
    (hp.pow_dvd_iff_le_factorization (by omega : i+1 ≠ 0)).2 le_rfl
  have rightNot : ¬ p^(v+1) ∣ i+1 := by
    rw [hp.pow_dvd_iff_le_factorization (by omega : i+1 ≠ 0)]
    change ¬ v+1 ≤ v
    omega
  have split : (n-i)+(i+1) = n+1 := by omega
  have leftLow : p^v ∣ n-i := by
    have sumDvd := (pow_dvd_pow p (show v ≤ v+1 by omega)).trans stable
    rw [← split] at sumDvd
    exact (Nat.dvd_add_iff_left rightLow).2 sumDvd
  have leftNot : ¬ p^(v+1) ∣ n-i := by
    intro h
    apply rightNot
    rw [← split] at stable
    exact (Nat.dvd_add_iff_right h).2 stable
  have low := (hp.pow_dvd_iff_le_factorization nonzero).1 leftLow
  have upper : ¬ v+1 ≤ (n-i).factorization p :=
    fun h => leftNot ((hp.pow_dvd_iff_le_factorization nonzero).2 h)
  exact Nat.le_antisymm (by omega : (n-i).factorization p ≤ v) low

/-- A factorial times a primorial suffices to remove every prime up to `B`.
The modulus grows with `B` only through the primorial. -/
theorem small_primes {n k B : ℕ} (large : k < n)
    (progression : (k+1).factorial * (∏ p ∈ (range (B+1)).filter Nat.Prime, p) ∣ n+1) :
    ∀ p, p.Prime → p ≤ B →
      (n.descFactorial (k+1)).factorization p ≤ (centralBinom n).factorization p := by
  intro p hp hB
  let F := ((k+1).factorial).factorization p
  have powFact : p^F ∣ (k+1).factorial :=
    (hp.pow_dvd_iff_le_factorization (factorial_ne_zero _)).2 le_rfl
  have primeProduct : p ∣ ∏ q ∈ (range (B+1)).filter Nat.Prime, q :=
    dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
  have stable : p^(F+1) ∣ n+1 := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul powFact primeProduct).trans progression
  rw [exact_window_factorization hp large stable]
  have supply : p^F ∣ centralBinom n :=
    ((pow_dvd_pow p (show F ≤ F+1 by omega)).trans stable).trans (succ_dvd_centralBinom n)
  exact (hp.pow_dvd_iff_le_factorization (centralBinom_pos n).ne').1 supply

/-- A quantitative version of the small-prime progression used in the square sieve. -/
private theorem small_progression {k B : ℕ} (hB : 2 ≤ B) (hk : k < B) :
    let M := (k+1).factorial * primorial B
    k+1 < M ∧
      (∀ p, p.Prime → p ∣ M → p ≤ B) ∧
      ∀ t p, p.Prime → p ≤ B →
        let n := M*(t+1)-1
        (n.descFactorial (k+1)).factorization p ≤ (centralBinom n).factorization p := by
  let M := (k+1).factorial * primorial B
  have primeLower : 2 ≤ primorial B := by
    simpa using primorial_mono hB
  have MLower : k+1 < M := by
    have h := Nat.mul_le_mul (self_le_factorial (k+1)) primeLower
    exact (show k+1 < (k+1)*2 by omega).trans_le h
  refine ⟨MLower, ?_, ?_⟩
  · intro p hp dvd
    rcases hp.dvd_mul.mp dvd with inFactorial | inPrimorial
    · exact (hp.dvd_factorial.mp inFactorial).trans (by omega)
    · have member : p ∈ (primorial B).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp,inPrimorial,primorial_ne_zero B⟩
      rw [primeFactors_primorial] at member
      exact (mem_primesLE.mp member).1
  · intro t p hp hbp
    let n := M*(t+1)-1
    have large : k < n := by
      have := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
      dsimp [n]
      omega
    have divides : M ∣ n+1 := by
      have positive : 0 < M*(t+1) := Nat.mul_pos (by omega) (by omega)
      have n1 : n+1 = M*(t+1) := by dsimp [n]; omega
      rw [n1]
      exact dvd_mul_right _ _
    exact small_primes large divides p hp hbp

private theorem desc_factorial_failure (n k p b : ℕ) (hn : k < n) (hp : k < p)
    (hfail : b < (n.descFactorial (k + 1)).factorization p) :
    ∃ i ∈ range (k + 1), b < (n - i).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun j hj => by
    have := mem_range.mp hj
    omega)] at hfail
  by_cases hex : ∃ i ∈ range (k + 1), (n - i).factorization p ≠ 0
  · obtain ⟨i, hi, hi0⟩ := hex
    have hin := mem_range.mp hi
    have hiD : p ∣ n - i := by
      by_contra h
      exact hi0 (Nat.factorization_eq_zero_of_not_dvd h)
    have hzero (j : ℕ) (hj : j ∈ range (k + 1)) (hji : j ≠ i) : (n - j).factorization p = 0 := by
      have hjn := mem_range.mp hj
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hjD
      have hmodi := Nat.mod_eq_of_modEq (Nat.modEq_of_dvd' (by omega) hiD).symm (by omega)
      have hmodj := Nat.mod_eq_of_modEq (Nat.modEq_of_dvd' (by omega) hjD).symm (by omega)
      exact hji (hmodj.symm.trans hmodi)
    rw [sum_eq_single i hzero (fun h => (h hi).elim)] at hfail
    exact ⟨i, hi, hfail⟩
  · push Not at hex
    rw [sum_eq_zero hex] at hfail
    omega

def H1 : Prop := ∀ k M B Q T d : ℕ, k + 1 < M → 2 ≤ B →
    k ≤ B → 0 < Q → 1 < T → Q ^ (2 * d + 1) ≤ T →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    (((range T).filter fun t => ∃ p ∈ Ioc B Q, p.Prime ∧
      (endpoint M t).centralBinom.factorization p < ((endpoint M t).descFactorial (k + 1)).factorization p).card : ℝ) ≤
        160 * (k + 1) * (5 / 6 : ℝ) ^ d * T

/-- A positive density margin independent of the large-prime cutoff exponent. -/
def H2 : Prop := ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
  let M := (k+1).factorial * primorial B
  ∃ δ : ℝ, 0 < δ ∧ ∀ d A : ℕ, ∃ Q T : ℕ, B ≤ Q ∧ A ≤ Q ∧
    M * A ^ 2 + A + 2 ≤ T ∧ Q ^ (2 * d + 1) ≤ T ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧ δ * (T : ℝ) ≤ G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → Q < p →
        p ∣ (endpoint M t).descFactorial (k + 1) → p ∣ (endpoint M t).centralBinom

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro medium density k
  obtain ⟨B, hB, hkB, hBdata⟩ := density k
  let M := (k+1).factorial * primorial B
  obtain ⟨hM, hSmooth, hSmall⟩ := small_progression (k := k) hB hkB
  obtain ⟨δ, hδ, hLarge⟩ := hBdata
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one
    (show 0 < δ / (640 * ((k : ℝ) + 1)) by positivity) (show (5 / 6 : ℝ) < 1 by norm_num)
  obtain ⟨A, hA⟩ := exists_nat_gt (12 * ((k : ℝ) + 1) / δ + 1)
  have hAReal : (0 : ℝ) < A := by
    linarith [show 0 ≤ 12 * ((k : ℝ) + 1) / δ by positivity]
  have hApos : 0 < A := by exact_mod_cast hAReal
  have hAscale : 12 * ((k : ℝ) + 1) < δ * A := by
    have h := (div_lt_iff₀ hδ).mp (show 12 * ((k : ℝ) + 1) / δ < A by linarith)
    linarith
  obtain ⟨Q, T, hBQ, hAQ, hT, hPeriod, G, hGT, hGsize, hGood⟩ := hLarge d A
  have hTpos : 1 < T := by omega
  have hQpos : 0 < Q := by omega
  let E := (range T).filter fun t => ∃ p ∈ Ioc B Q, p.Prime ∧
    (endpoint M t).centralBinom.factorization p < ((endpoint M t).descFactorial (k + 1)).factorization p
  have hEsize : (E.card : ℝ) < δ * T / 4 := by
    have hE := medium k M B Q T d hM hB hkB.le hQpos hTpos hPeriod hSmooth
    have hcoef := (lt_div_iff₀ (show 0 < 640 * ((k : ℝ) + 1) by positivity)).mp hd
    have hMlt := mul_lt_mul_of_pos_right hcoef (show 0 < (T : ℝ) by exact_mod_cast (by omega : 0 < T))
    exact hE.trans_lt (by nlinarith)
  obtain ⟨S, hScard, hSbad⟩ := square_sieve (B := Q) (T := T) (k := k) (M := M)
    (by omega) hM (fun p hp hpm => (hSmooth p hp hpm).trans hBQ)
  have hSquares : (S.card : ℝ) < δ * T / 4 := by
    have hDiv : A * (T / Q) ≤ T :=
      (Nat.mul_le_mul_right (T / Q) hAQ).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
    have hSqrt : A * Nat.sqrt (M * T) ≤ T := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le T)
      have hn : Nat.sqrt (M * T) ^ 2 ≤ M * T := by simpa [sq] using Nat.sqrt_le (M * T)
      calc
        _ = A ^ 2 * Nat.sqrt (M * T) ^ 2 := by rw [mul_pow]
        _ ≤ A ^ 2 * (M * T) := Nat.mul_le_mul_left _ hn
        _ = (M * A ^ 2) * T := by ring
        _ ≤ T ^ 2 := by
          rw [_root_.sq T]
          have hScale : M * A ^ 2 ≤ T :=
            (Nat.le_add_right (M * A ^ 2) A).trans ((Nat.le_add_right _ 2).trans hT)
          exact Nat.mul_le_mul_right T hScale
    have hSum : A * (T / Q + Nat.sqrt (M * T) + 1) ≤ 3 * T := by
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    have hScard' : A * S.card ≤ 3 * (k + 1) * T := calc
      _ ≤ A * ((k + 1) * (T / Q + Nat.sqrt (M * T) + 1)) := Nat.mul_le_mul_left _ hScard
      _ = (k + 1) * (A * (T / Q + Nat.sqrt (M * T) + 1)) := by ring
      _ ≤ (k + 1) * (3 * T) := Nat.mul_le_mul_left _ hSum
      _ = _ := by ring
    have hScast : (A : ℝ) * S.card ≤ 3 * ((k : ℝ) + 1) * T := by exact_mod_cast hScard'
    apply (mul_lt_mul_iff_of_pos_left hAReal).mp
    have hlt := mul_lt_mul_of_pos_right hAscale (show 0 < (T : ℝ) by exact_mod_cast (by omega : 0 < T))
    nlinarith
  have hUnion : ((E ∪ S).card : ℝ) ≤ (E.card : ℝ) + S.card := by exact_mod_cast card_union_le E S
  have hNot : ¬ G ⊆ E ∪ S := by
    intro h
    have hc : (G.card : ℝ) ≤ (E ∪ S).card := by exact_mod_cast card_le_card h
    have hpos : 0 < δ * (T : ℝ) := by positivity
    linarith
  obtain ⟨t, ht, hn⟩ := Finset.not_subset.mp hNot
  let n := endpoint M t
  have hkn : k < n := by
    have := Nat.le_mul_of_pos_right M (show 0 < t + 1 by omega)
    unfold n endpoint
    omega
  have hn0 : n.descFactorial (k + 1) ≠ 0 := by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  refine ⟨n, (Nat.factorization_le_iff_dvd hn0 (Nat.centralBinom_pos n).ne').mp ?_⟩
  intro p
  by_cases hp : p.Prime
  · by_cases hpB : p ≤ B
    · exact hSmall t p hp hpB
    · by_cases hpQ : p ≤ Q
      · by_contra! hf
        exact hn (mem_union_left _ (mem_filter.mpr ⟨hGT ht, p, mem_Ioc.mpr ⟨by omega, hpQ⟩, hp, hf⟩))
      · have hV : (n.descFactorial (k + 1)).factorization p ≤ 1 := by
          by_contra! hV
          obtain ⟨i, hi, hv⟩ := desc_factorial_failure n k p 1 hkn (by omega) hV
          have hik : i ≤ k := by have := mem_range.mp hi; omega
          have hpd := (hp.pow_dvd_iff_le_factorization (by omega : n - i ≠ 0)).2 (by omega : 2 ≤ (n-i).factorization p)
          exact hn (mem_union_right _ (hSbad t (mem_range.mp (hGT ht)) i hik p hp (by omega) hpd))
        by_cases hpd : p ∣ n.descFactorial (k + 1)
        · have hc := hGood t ht p hp (by omega) hpd
          exact hV.trans (hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hc)
        · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
          exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos396_erdos_396_R6
