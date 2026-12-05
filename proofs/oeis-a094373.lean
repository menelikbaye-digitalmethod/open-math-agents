import OMAStatements.S_oeis_a094373
import Mathlib

-- Problem: A094373: Expansion of (1-x-x^2)/((1-x)*(1-2*x)).
-- Upstream: formal-conjectures statements/oeis-a094373.lean:0 (declaration OMA.S_oeis_a094373.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write V(k) = v_2(k!). Then 2^n | k! iff n ≤ V(k), V(k+1) = V(k) + v_2(k+1), so A007843(n) = k
(k ≥ 2) iff V(k-1) < n ≤ V(k), and A007843(n) = 1 iff n = 0. Hence the values of A007843 are 1 and the
even numbers 2m, the value 2m being taken v_2(2m) = v_2(m) + 1 times: the second sequence is
second(1) = 1 and second(j) = v_2(j-1) + 1 for j ≥ 2.
For n ≥ 2 write n - 1 = 2^t (2r+1). The block of length 2^(t+1)+1 starting at n is a palindrome: the
positions i and 2^(t+1) - i are x = n-1+i and y = n-1+2^(t+1)-i with x + y = 2^(t+1)(2r+2), and away from
the centre neither x nor y is divisible by 2^(t+1), so v_2(x) = v_2(y). A shorter block fails at its ends,
since the only number of 2-adic valuation t in (n-1, n-1+2^(t+1)) would be n-1+2^t, which has valuation
> t. So third(n) = 2^(v_2(n-1)+1) + 1 for n ≥ 2, and the first occurrences are at 1 and at 2^t + 1;
A094373 is 1, 2^k + 1 (k ≥ 0). -/

namespace OMA.P_oeis_a094373

open OMA.S_oeis_a094373 PowerSeries

private noncomputable def V (k : ℕ) : ℕ := padicValNat 2 k.factorial

private lemma V_succ (k : ℕ) : V (k + 1) = V k + padicValNat 2 (k + 1) := by
  unfold V
  rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k), add_comm]

private lemma V_mono : Monotone V :=
  monotone_nat_of_le_succ (fun k => by rw [V_succ]; omega)

private lemma V_one : V 1 = 0 := by simp [V]

private lemma V_two_mul (m : ℕ) : m ≤ V (2 * m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h1 : V (2 * (m + 1)) = V (2 * m + 1) + padicValNat 2 (2 * m + 2) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, V_succ]
    have h2 : 1 ≤ padicValNat 2 (2 * m + 2) :=
      one_le_padicValNat_of_dvd (by omega) ⟨m + 1, by ring⟩
    have h3 := V_mono (show 2 * m ≤ 2 * m + 1 by omega)
    omega

private lemma dvd_fact_iff (n k : ℕ) : 2 ^ n ∣ k.factorial ↔ n ≤ V k :=
  padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)

private lemma S_nonempty (n : ℕ) : ({k : ℕ | 0 < k ∧ 2 ^ n ∣ k.factorial} : Set ℕ).Nonempty := by
  refine ⟨2 * (n + 1), by omega, ?_⟩
  rw [dvd_fact_iff]
  have := V_two_mul (n + 1)
  omega

private lemma A_mem (n : ℕ) : 0 < A007843 n ∧ n ≤ V (A007843 n) := by
  have h : A007843 n ∈ ({k : ℕ | 0 < k ∧ 2 ^ n ∣ k.factorial} : Set ℕ) := Nat.sInf_mem (S_nonempty n)
  exact ⟨h.1, (dvd_fact_iff _ _).1 h.2⟩

private lemma A_min (n k : ℕ) (hk : 0 < k) (h : n ≤ V k) : A007843 n ≤ k :=
  Nat.sInf_le ⟨hk, (dvd_fact_iff _ _).2 h⟩

private lemma A_eq_iff (n k : ℕ) (hk : 0 < k) :
    A007843 n = k ↔ n ≤ V k ∧ ∀ k', 0 < k' → k' < k → V k' < n := by
  constructor
  · rintro rfl
    refine ⟨(A_mem n).2, fun k' hk' hlt => ?_⟩
    by_contra hc
    push_neg at hc
    have := A_min n k' hk' hc
    omega
  · rintro ⟨h1, h2⟩
    apply le_antisymm (A_min n k hk h1)
    by_contra hc
    push_neg at hc
    have := h2 _ (A_mem n).1 hc
    have := (A_mem n).2
    omega

private lemma A_eq_one (n : ℕ) : A007843 n = 1 ↔ n = 0 := by
  rw [A_eq_iff n 1 one_pos, V_one]
  constructor
  · rintro ⟨h, -⟩
    omega
  · rintro rfl
    exact ⟨le_refl 0, fun k' h1 h2 => by omega⟩

private lemma A_eq_ge2 (n k : ℕ) (hk : 2 ≤ k) : A007843 n = k ↔ V (k - 1) < n ∧ n ≤ V k := by
  rw [A_eq_iff n k (by omega)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 (k - 1) (by omega) (by omega), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun k' _ hk' => lt_of_le_of_lt (V_mono (by omega : k' ≤ k - 1)) h1⟩

private lemma range_iff (v : ℕ) : v ∈ Set.range A007843 ↔ v = 1 ∨ (2 ≤ v ∧ 2 ∣ v) := by
  constructor
  · rintro ⟨n, rfl⟩
    have h0 := (A_mem n).1
    by_cases h1 : A007843 n = 1
    · exact Or.inl h1
    · right
      have h2 : 2 ≤ A007843 n := by omega
      refine ⟨h2, ?_⟩
      have h3 := (A_eq_ge2 n _ h2).1 rfl
      have hs := V_succ (A007843 n - 1)
      rw [Nat.sub_add_cancel (by omega)] at hs
      have : 1 ≤ padicValNat 2 (A007843 n) := by omega
      exact dvd_of_one_le_padicValNat this
  · rintro (rfl | ⟨h2, hd⟩)
    · exact ⟨0, (A_eq_one 0).2 rfl⟩
    · refine ⟨V v, (A_eq_ge2 _ v h2).2 ⟨?_, le_refl _⟩⟩
      have hs := V_succ (v - 1)
      rw [Nat.sub_add_cancel (by omega)] at hs
      have : 1 ≤ padicValNat 2 v := one_le_padicValNat_of_dvd (by omega) hd
      omega

/-- `Nat.nth p` is the strictly increasing enumeration of `p`. -/
private lemma nth_eq_of_strictMono (p : ℕ → Prop) (f : ℕ → ℕ) (hf : StrictMono f)
    (hp : ∀ v, p v ↔ ∃ j, f j = v) (j : ℕ) : Nat.nth p j = f j := by
  have hinf : (Set.ofPred p).Infinite :=
    Set.infinite_of_injective_forall_mem hf.injective
      (fun j => show p (f j) from (hp _).2 ⟨j, rfl⟩)
  have hU : ∀ n : ℕ, ∀ hfin : (Set.ofPred p).Finite, n < hfin.toFinset.card :=
    fun n hfin => absurd hfin hinf
  have key := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := p) f
    (fun v hv => by
      obtain ⟨i, hi⟩ := (hp v).1 hv
      exact ⟨i, hU i, hi⟩)
    (fun x _ => show p (f x) from (hp (f x)).2 ⟨x, rfl⟩)
    (hf.strictMonoOn _)
  exact (key (show j ∈ {n : ℕ | ∀ hfin : (Set.ofPred p).Finite, n < hfin.toFinset.card} from hU j)).symm

private lemma val_eq (j : ℕ) : val j = if j = 0 then 1 else 2 * j := by
  have hp : (fun v => v ∈ Set.range A007843) = (fun v => v = 1 ∨ (2 ≤ v ∧ 2 ∣ v)) :=
    funext fun v => propext (range_iff v)
  unfold val
  rw [hp]
  apply nth_eq_of_strictMono _ (fun j => if j = 0 then 1 else 2 * j)
  · intro a b hab
    dsimp only
    split_ifs <;> omega
  · intro v
    constructor
    · rintro (rfl | ⟨h2, ⟨c, rfl⟩⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨c, by rw [if_neg (by omega)]⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : i = 0
      · left
        simp [hi]
      · right
        rw [if_neg hi]
        exact ⟨by omega, ⟨i, rfl⟩⟩

private lemma card_of (P : ℕ → Prop) (s : Finset ℕ) (h : ∀ n, P n ↔ n ∈ s) :
    Nat.card {n : ℕ // P n} = s.card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma second_eq (j : ℕ) (hj : 2 ≤ j) : second j = padicValNat 2 (j - 1) + 1 := by
  unfold second
  have hv : val (j - 1) = 2 * (j - 1) := by rw [val_eq, if_neg (by omega)]
  rw [hv, card_of _ (Finset.Ioc (V (2 * (j - 1) - 1)) (V (2 * (j - 1))))
    (fun n => (A_eq_ge2 n _ (by omega)).trans Finset.mem_Ioc.symm), Nat.card_Ioc]
  have hs := V_succ (2 * (j - 1) - 1)
  rw [show 2 * (j - 1) - 1 + 1 = 2 * (j - 1) by omega] at hs
  rw [hs, Nat.add_sub_cancel_left, padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  omega

private lemma v2_of (t r : ℕ) : padicValNat 2 (2 ^ t * (2 * r + 1)) = t := by
  rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

private lemma notdvd (P r i : ℕ) (hP : 0 < P) (hi : i ≤ 2 * P) (hne : i ≠ P) :
    ¬ (2 * P) ∣ P * (2 * r + 1) + i := by
  rintro ⟨q, hq⟩
  have hPi : P ∣ i := by
    have : P ∣ P * (2 * r + 1) + i := ⟨2 * q, by rw [hq]; ring⟩
    exact (Nat.dvd_add_right ⟨2 * r + 1, rfl⟩).1 this
  obtain ⟨d, rfl⟩ := hPi
  have h1 : 2 * r + 1 + d = 2 * q := by
    apply Nat.eq_of_mul_eq_mul_left hP
    rw [show P * (2 * r + 1 + d) = P * (2 * r + 1) + P * d by ring, hq]
    ring
  have h2 : d ≤ 2 := by
    by_contra hc
    push_neg at hc
    have : P * 3 ≤ P * d := Nat.mul_le_mul_left P hc
    omega
  have h3 : d ≠ 1 := by
    rintro rfl
    exact hne (mul_one P)
  omega

private lemma v2_eq_of_dvd_iff (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ s, 2 ^ s ∣ x ↔ 2 ^ s ∣ y) : padicValNat 2 x = padicValNat 2 y := by
  apply le_antisymm
  · rw [← padicValNat_dvd_iff_le hy, ← h]
    exact pow_padicValNat_dvd
  · rw [← padicValNat_dvd_iff_le hx, h]
    exact pow_padicValNat_dvd

private lemma pal (t r i : ℕ) (hi : i ≤ 2 * 2 ^ t) :
    padicValNat 2 (2 ^ t * (2 * r + 1) + i) =
      padicValNat 2 (2 ^ t * (2 * r + 1) + (2 * 2 ^ t - i)) := by
  have hP : 0 < 2 ^ t := Nat.two_pow_pos t
  by_cases hc : i = 2 ^ t
  · subst hc
    congr 2
    omega
  · have hx := notdvd (2 ^ t) r i hP hi hc
    have hy := notdvd (2 ^ t) r (2 * 2 ^ t - i) hP (by omega) (by omega)
    have hpos : 0 < 2 ^ t * (2 * r + 1) := by positivity
    apply v2_eq_of_dvd_iff _ _ (by omega) (by omega)
    have hsum : 2 ^ t * (2 * r + 1) + i + (2 ^ t * (2 * r + 1) + (2 * 2 ^ t - i)) =
        2 * 2 ^ t * (2 * (r + 1)) := by
      have e : i + (2 * 2 ^ t - i) = 2 * 2 ^ t := by omega
      calc 2 ^ t * (2 * r + 1) + i + (2 ^ t * (2 * r + 1) + (2 * 2 ^ t - i))
          = 2 * (2 ^ t * (2 * r + 1)) + (i + (2 * 2 ^ t - i)) := by ring
        _ = 2 * 2 ^ t * (2 * (r + 1)) := by rw [e]; ring
    intro s
    by_cases hs : s ≤ t + 1
    · have hd : 2 ^ s ∣ 2 ^ t * (2 * r + 1) + i + (2 ^ t * (2 * r + 1) + (2 * 2 ^ t - i)) := by
        rw [hsum]
        exact Dvd.dvd.mul_right (by rw [← pow_succ']; exact pow_dvd_pow 2 hs) _
      constructor
      · intro h1
        have := Nat.dvd_sub hd h1
        rwa [Nat.add_sub_cancel_left] at this
      · intro h2
        have := Nat.dvd_sub hd h2
        rwa [Nat.add_sub_cancel] at this
    · push_neg at hs
      have hdiv : 2 * 2 ^ t ∣ 2 ^ s := by
        rw [← pow_succ']
        exact pow_dvd_pow 2 (by omega)
      constructor
      · intro h1
        exact absurd (dvd_trans hdiv h1) hx
      · intro h2
        exact absurd (dvd_trans hdiv h2) hy

private lemma third_eq' (n t r : ℕ) (hn : n = 2 ^ t * (2 * r + 1) + 1) :
    third n = 2 ^ (t + 1) + 1 := by
  have hP : 0 < 2 ^ t := Nat.two_pow_pos t
  have hpos : 0 < 2 ^ t * (2 * r + 1) := by positivity
  have hn1 : n ≠ 1 := by omega
  have hsec : ∀ i, second (n + i) = padicValNat 2 (2 ^ t * (2 * r + 1) + i) + 1 := by
    intro i
    rw [second_eq _ (by omega)]
    congr 2
    omega
  have hmem : 2 ^ (t + 1) + 1 ∈
      {L : ℕ | 1 < L ∧ ∀ i < L, second (n + i) = second (n + (L - 1 - i))} := by
    refine ⟨by have := Nat.two_pow_pos (t + 1); omega, fun i hi => ?_⟩
    have hi' : i ≤ 2 * 2 ^ t := by rw [pow_succ] at hi; omega
    rw [hsec, hsec, show 2 ^ (t + 1) + 1 - 1 - i = 2 * 2 ^ t - i by rw [pow_succ]; omega,
      pal t r i hi']
  unfold third
  rw [if_neg hn1]
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro L ⟨hL1, hL2⟩
  by_contra hc
  push_neg at hc
  have h0 := hL2 0 (by omega)
  rw [hsec, hsec, Nat.sub_zero, add_zero, v2_of] at h0
  have hy0 : 2 ^ t * (2 * r + 1) + (L - 1) ≠ 0 := by omega
  have hd1 : 2 ^ t ∣ 2 ^ t * (2 * r + 1) + (L - 1) :=
    (padicValNat_dvd_iff_le hy0).2 (by omega)
  have hd2 : ¬ 2 ^ (t + 1) ∣ 2 ^ t * (2 * r + 1) + (L - 1) := fun h => by
    have := (padicValNat_dvd_iff_le hy0).1 h
    omega
  obtain ⟨d, hd⟩ := (Nat.dvd_add_right (dvd_mul_right (2 ^ t) (2 * r + 1))).1 hd1
  have hd_pos : d ≠ 0 := by
    rintro rfl
    omega
  have hd_lt : d < 2 := by
    by_contra hc2
    push_neg at hc2
    have : 2 ^ t * 2 ≤ 2 ^ t * d := Nat.mul_le_mul_left _ hc2
    rw [pow_succ] at hc
    omega
  have hd1' : d = 1 := by omega
  apply hd2
  rw [hd, hd1', show 2 ^ t * (2 * r + 1) + 2 ^ t * 1 = 2 ^ (t + 1) * (r + 1) by rw [pow_succ]; ring]
  exact dvd_mul_right _ _

private lemma third_formula (n : ℕ) (hn : 2 ≤ n) :
    third n = 2 ^ (padicValNat 2 (n - 1) + 1) + 1 := by
  obtain ⟨t, o, ho, hno⟩ := Nat.exists_eq_two_pow_mul_odd (show n - 1 ≠ 0 by omega)
  obtain ⟨r, rfl⟩ := ho
  rw [hno, v2_of, third_eq' n t r (by omega)]

private lemma third_one : third 1 = 1 := by
  unfold third
  rw [if_pos rfl]

private lemma a_formula (a : ℕ → ℕ)
    (h : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X)) = 1 - X - X ^ 2) :
    a 0 = 1 ∧ ∀ k, a (k + 1) = 2 ^ k + 1 := by
  obtain ⟨A, hA⟩ : ∃ A : ℤ⟦X⟧, A = PowerSeries.mk (fun n => (a n : ℤ)) := ⟨_, rfl⟩
  rw [← hA] at h
  have hc : ∀ n, coeff n A = (a n : ℤ) := by
    intro n
    rw [hA, coeff_mk]
  have e : ∀ n, coeff n A - (coeff n (A * X ^ 1) + coeff n (A * X ^ 1) + coeff n (A * X ^ 1)) +
      (coeff n (A * X ^ 2) + coeff n (A * X ^ 2)) = coeff n (1 - X - X ^ 2 : ℤ⟦X⟧) := by
    intro n
    rw [← h, show A * ((1 - X) * (1 - 2 * X)) =
      A - (A * X ^ 1 + A * X ^ 1 + A * X ^ 1) + (A * X ^ 2 + A * X ^ 2) by ring]
    simp only [map_add, map_sub]
  have rhs : ∀ n, coeff n (1 - X - X ^ 2 : ℤ⟦X⟧) =
      (if n = 0 then 1 else 0) - (if n = 1 then 1 else 0) - (if n = 2 then 1 else 0) := by
    intro n
    rw [map_sub, map_sub, coeff_one, coeff_X, coeff_X_pow]
  have e0 := e 0
  rw [coeff_mul_X_pow', coeff_mul_X_pow', if_neg (by omega), if_neg (by omega), hc, rhs] at e0
  have e1 := e 1
  rw [coeff_mul_X_pow', coeff_mul_X_pow', if_pos (by omega), if_neg (by omega), hc, hc, rhs] at e1
  have e2 := e 2
  rw [coeff_mul_X_pow', coeff_mul_X_pow', if_pos (by omega), if_pos (by omega), hc, hc, hc,
    rhs] at e2
  have e3 : ∀ n, (a (n + 3) : ℤ) - (a (n + 2) + a (n + 2) + a (n + 2)) + (a (n + 1) + a (n + 1)) = 0 := by
    intro n
    have := e (n + 3)
    rw [coeff_mul_X_pow', coeff_mul_X_pow', if_pos (by omega), if_pos (by omega), hc, hc, hc, rhs,
      show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    simpa using this
  simp only [show (2 : ℕ) - 1 = 1 from rfl,
    show (2 : ℕ) - 2 = 0 from rfl] at e0 e1 e2
  norm_num at e0 e1 e2
  have h0 : (a 0 : ℤ) = 1 := by linarith
  have h1 : (a 1 : ℤ) = 2 := by linarith
  have h2 : (a 2 : ℤ) = 3 := by linarith
  have key : ∀ k, (a (k + 1) : ℤ) = 2 ^ k + 1 ∧ (a (k + 2) : ℤ) = 2 ^ (k + 1) + 1 := by
    intro k
    induction k with
    | zero => exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have := e3 k
      rw [ih.1, ih.2] at this
      have p1 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
      have p2 : (2 : ℤ) ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
      rw [show k + 1 + 2 = k + 3 by ring, p2]
      rw [p1] at this
      linarith
  refine ⟨by exact_mod_cast h0, fun k => ?_⟩
  have := (key k).1
  exact_mod_cast this

end OMA.P_oeis_a094373

open OMA.S_oeis_a094373 OMA.P_oeis_a094373 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a094373.main := by
  intro a h
  obtain ⟨ha0, ha⟩ := a_formula a h
  have hmono : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro k
    cases k with
    | zero => rw [ha0, ha 0]; norm_num
    | succ k =>
      rw [ha k, ha (k + 1), pow_succ]
      have := Nat.two_pow_pos k
      omega
  have hfirst : ∀ n, firstOcc n ↔ ∃ k, a k = n := by
    intro n
    constructor
    · rintro ⟨hn1, hn2⟩
      by_cases h1 : n = 1
      · exact ⟨0, by rw [ha0, h1]⟩
      · obtain ⟨t, o, ho, hno⟩ := Nat.exists_eq_two_pow_mul_odd (show n - 1 ≠ 0 by omega)
        obtain ⟨r, rfl⟩ := ho
        by_cases hr : r = 0
        · subst hr
          refine ⟨t + 1, ?_⟩
          rw [ha t]
          omega
        · exfalso
          have hP := Nat.two_pow_pos t
          have h3 : 2 ^ t * 3 ≤ 2 ^ t * (2 * r + 1) := Nat.mul_le_mul_left _ (by omega)
          apply hn2 (2 ^ t + 1) (by omega) (by omega)
          rw [third_formula _ (by omega), third_formula n (by omega), hno, v2_of,
            Nat.add_sub_cancel, padicValNat.prime_pow]
    · rintro ⟨k, rfl⟩
      refine ⟨?_, ?_⟩
      · cases k with
        | zero => rw [ha0]
        | succ k => rw [ha k]; exact Nat.le_add_left 1 _
      · intro m hm1 hm2
        cases k with
        | zero => rw [ha0] at hm2; omega
        | succ k =>
          rw [ha k] at hm2 ⊢
          have hP := Nat.two_pow_pos k
          rw [third_formula (2 ^ k + 1) (by omega), Nat.add_sub_cancel, padicValNat.prime_pow]
          by_cases hm : m = 1
          · subst hm
            rw [third_one]
            have := Nat.two_pow_pos (k + 1)
            omega
          · rw [third_formula m (by omega)]
            have hw : padicValNat 2 (m - 1) < k := by
              have hle : 2 ^ padicValNat 2 (m - 1) ≤ m - 1 :=
                Nat.le_of_dvd (by omega) pow_padicValNat_dvd
              by_contra hc
              push_neg at hc
              have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hc
              omega
            have h4 : 2 ^ (padicValNat 2 (m - 1) + 1) ≤ 2 ^ k :=
              Nat.pow_le_pow_right (show 2 > 0 by norm_num) (by omega)
            rw [pow_succ 2 k]
            omega
  refine ⟨fun k => nth_eq_of_strictMono firstOcc a hmono hfirst k, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hP := Nat.two_pow_pos m
  rw [show m + 2 - 1 = m + 1 by omega, ha m, ha (m + 1), third_formula _ (by omega),
    Nat.add_sub_cancel, padicValNat.prime_pow]

