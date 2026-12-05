import OMAStatements.S_oeis_a392096
import Mathlib

namespace OMA.A392096Proof

open OMA.S_oeis_a392096

private lemma mem_srsPositions {k j : ℕ} :
    j ∈ srsPositions k ↔
      1 ≤ j ∧ j * (j + 1) ≤ 2 * k ∧
        (if j % 2 = 1 then j ∣ k else j ∣ (k - j / 2)) := by
  unfold srsPositions
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2, h3⟩
    have hj : j ≤ j * (j + 1) := Nat.le_mul_of_pos_right j (by omega)
    omega

private lemma pairwise_srsPositions (k : ℕ) : (srsPositions k).Pairwise (· < ·) := by
  unfold srsPositions
  exact List.Pairwise.filter _ List.pairwise_lt_range

private lemma one_mem_srsPositions {k : ℕ} (hk : 1 ≤ k) : 1 ∈ srsPositions k := by
  rw [mem_srsPositions]
  exact ⟨le_rfl, by omega, by simp⟩

private lemma two_pow_mul_odd_eq {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ a * x = 2 ^ b * y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    | succ b =>
      simp only [pow_succ', mul_assoc] at h
      have h' : 2 ^ a * x = 2 ^ b * y := by omega
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

private lemma even_dvd_iff {k a u j : ℕ}
    (hk : k = 2 ^ a * u) (hu : u % 2 = 1)
    (hj1 : 1 ≤ j) (hj2 : j * (j + 1) ≤ 2 * k) (hje : j % 2 = 0) :
    j ∣ (k - j / 2) ↔ ∃ d, d ∣ u ∧ j = 2 ^ (a + 1) * d := by
  have hj_even : j = 2 * (j / 2) := by omega
  set m := j / 2
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : m < k := by
    have hmul : 2 * m * (2 * m + 1) ≤ 2 * k := by rw [← hj_even]; exact hj2
    nlinarith
  constructor
  · rintro ⟨t, ht⟩
    have h1 : k - m = 2 * m * t := by rw [← hj_even]; exact ht
    have hkm_add : k = m + 2 * m * t := by omega
    have hkm : k = m * (2 * t + 1) := by rw [hkm_add]; ring
    set b := m.factorization 2
    set d := m / 2 ^ b
    have hbm : 2 ^ b * d = m := Nat.ordProj_mul_ordCompl_eq_self m 2
    have hd_ndvd : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hd_odd : d % 2 = 1 := by omega
    have hodd : (d * (2 * t + 1)) % 2 = 1 := by rw [Nat.mul_mod, hd_odd]; omega
    have heq : 2 ^ a * u = 2 ^ b * (d * (2 * t + 1)) := by
      calc 2 ^ a * u = k := hk.symm
        _ = m * (2 * t + 1) := hkm
        _ = (2 ^ b * d) * (2 * t + 1) := by rw [hbm]
        _ = 2 ^ b * (d * (2 * t + 1)) := by ring
    obtain ⟨hab, hud⟩ := two_pow_mul_odd_eq hu hodd heq
    refine ⟨d, ⟨2 * t + 1, hud⟩, ?_⟩
    rw [hj_even, ← hbm, hab, pow_succ']
    ring
  · rintro ⟨d, ⟨w, hdw⟩, hjd⟩
    have hm_eq : m = 2 ^ a * d := by
      have h1 : 2 * m = 2 * (2 ^ a * d) := by
        calc 2 * m = j := hj_even.symm
          _ = 2 ^ (a + 1) * d := hjd
          _ = 2 * (2 ^ a * d) := by rw [pow_succ']; ring
      omega
    have hw_odd : w % 2 = 1 := by
      have hu2 : ¬ 2 ∣ u := by omega
      have hw2 : ¬ 2 ∣ w := fun h => hu2 (dvd_trans h ⟨d, by rw [hdw, mul_comm]⟩)
      omega
    have hk_eq : k = m + 2 * m * (w / 2) := by
      calc k = 2 ^ a * u := hk
        _ = 2 ^ a * (d * w) := by rw [hdw]
        _ = (2 ^ a * d) * w := by ring
        _ = m * (2 * (w / 2) + 1) := by rw [hm_eq]; congr 1; omega
        _ = m + 2 * m * (w / 2) := by ring
    refine ⟨w / 2, ?_⟩
    have : k - m = 2 * m * (w / 2) := by omega
    calc k - m = 2 * m * (w / 2) := this
      _ = j * (w / 2) := by rw [← hj_even]

private def targetVal : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | _ => 0

private lemma length_replicate_flatten (m : ℕ) :
    (List.replicate m ([1, 2, 1, 0] : List ℤ)).flatten.length = 4 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ, List.flatten_cons, ih]
    omega

private lemma getElem_replicate_flatten (m i : ℕ)
    (hi : i < (List.replicate m ([1, 2, 1, 0] : List ℤ)).flatten.length) :
    (List.replicate m ([1, 2, 1, 0] : List ℤ)).flatten[i] = targetVal (i % 4) := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append,
      List.length_cons, List.length_nil] at hi ⊢
    by_cases h4 : i < 4
    · have hget : (([1, 2, 1, 0] : List ℤ) ++
          (List.replicate m ([1, 2, 1, 0] : List ℤ)).flatten)[i] =
          ([1, 2, 1, 0] : List ℤ)[i] :=
        List.getElem_append_left (by simp; omega)
      rw [hget]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        rfl
    · have hi' : 4 ≤ i := by omega
      have hget : (([1, 2, 1, 0] : List ℤ) ++
          (List.replicate m ([1, 2, 1, 0] : List ℤ)).flatten)[i] =
          (List.replicate m ([1, 2, 1, 0] : List ℤ)).flatten[i - 4] :=
        List.getElem_append_right (by simp; omega)
      rw [hget, ih (i - 4) (by simp at hi; omega)]
      have hmod : (i - 4) % 4 = i % 4 := by omega
      rw [hmod]

private lemma getElem_target_pattern (r i : ℕ) (_hr : 1 ≤ r)
    (hi : i < ((List.replicate (r - 1) ([1, 2, 1, 0] : List ℤ)).flatten ++ [1, 2, 1]).length) :
    ((List.replicate (r - 1) ([1, 2, 1, 0] : List ℤ)).flatten ++ [1, 2, 1])[i] =
      targetVal (i % 4) := by
  have hlen : (List.replicate (r - 1) ([1, 2, 1, 0] : List ℤ)).flatten.length = 4 * (r - 1) :=
    length_replicate_flatten (r - 1)
  by_cases hlt : i < (List.replicate (r - 1) ([1, 2, 1, 0] : List ℤ)).flatten.length
  · rw [List.getElem_append_left hlt]
    exact getElem_replicate_flatten (r - 1) i hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    simp only [List.length_append, hlen, List.length_cons, List.length_nil] at hi
    have hidx : i - 4 * (r - 1) = 0 ∨ i - 4 * (r - 1) = 1 ∨ i - 4 * (r - 1) = 2 := by
      omega
    have hle : 4 * (r - 1) ≤ i := by omega
    have hsub : ([1, 2, 1] : List ℤ)[i - (List.replicate (r - 1) ([1, 2, 1, 0] : List ℤ)).flatten.length]'(by
          simp [hlen] at hi ⊢; omega) =
        ([1, 2, 1] : List ℤ)[i - 4 * (r - 1)]'(by simp; omega) := by
      simp [hlen]
    rw [hsub]
    rcases hidx with h0 | h1 | h2
    · simp only [h0]
      have hm : i % 4 = 0 := by omega
      rw [hm]; rfl
    · simp only [h1]
      have hm : i % 4 = 1 := by omega
      rw [hm]; rfl
    · simp only [h2]
      have hm : i % 4 = 2 := by omega
      rw [hm]; rfl

private def stepWidth (acc : ℤ) (j : ℕ) : ℤ :=
  if j % 2 = 1 then acc + 1 else acc - 1

private lemma getElem_scanl_succ (L : List ℕ) (init : ℤ) (i : ℕ) (hi : i < L.length) :
    (L.scanl stepWidth init)[i + 1]'(by simp [List.length_scanl]; omega) =
      stepWidth ((L.scanl stepWidth init)[i]'(by simp [List.length_scanl]; omega)) L[i] := by
  induction L generalizing init i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp [List.scanl_cons, List.getElem_scanl]
    | succ i =>
      simp only [List.scanl_cons, List.getElem_cons_succ, List.length_cons] at hi ⊢
      exact ih (stepWidth init a) i (by omega)

private lemma positions_length_and_parity {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hp : srsWidthPattern k =
      (List.replicate (r - 1) ([1, 2, 1, 0] : List ℤ)).flatten ++ [1, 2, 1]) :
    (srsPositions k).length = 2 * r ∧
      ∀ i (hi : i < (srsPositions k).length),
        ((srsPositions k)[i] % 2 = 1) ↔ i % 4 < 2 := by
  set P := srsPositions k
  set wL := srsWidthHalf k
  have hwL_len : wL.length = P.length := by
    simp only [wL, srsWidthHalf, List.length_tail, List.length_scanl, P]
    omega
  have hP_pos : 1 ≤ P.length := List.length_pos_of_mem (one_mem_srsPositions hk)
  have hrev_len : wL.reverse.tail.length = P.length - 1 := by
    simp [List.length_reverse, hwL_len]
  have hpat_len : (srsWidthPattern k).length = 2 * P.length - 1 := by
    unfold srsWidthPattern
    simp only [List.length_append]
    rw [← show wL = srsWidthHalf k from rfl, hwL_len, hrev_len]
    omega
  have hrhs_len : ((List.replicate (r - 1) ([1, 2, 1, 0] : List ℤ)).flatten ++ [1, 2, 1]).length =
      4 * r - 1 := by
    simp
    omega
  have hlen : P.length = 2 * r := by
    have := congrArg List.length hp
    rw [hpat_len, hrhs_len] at this
    omega
  refine ⟨hlen, ?_⟩
  have hwL_get : ∀ i (hi : i < 2 * r),
      wL[i]'(by omega) = targetVal (i % 4) := by
    intro i hi
    have hleft : (srsWidthPattern k)[i]'(by rw [hpat_len, hlen]; omega) =
        wL[i]'(by omega) := by
      unfold srsWidthPattern
      exact List.getElem_append_left (by rw [← show wL = srsWidthHalf k from rfl, hwL_len, hlen]; exact hi)
    have hright : (srsWidthPattern k)[i]'(by rw [hpat_len, hlen]; omega) = targetVal (i % 4) := by
      simp only [hp]
      exact getElem_target_pattern r i (by omega) (by rw [hrhs_len]; omega)
    exact hleft.symm.trans hright
  have hwL_scan : ∀ i (hi : i < P.length),
      wL[i]'(by omega) = (P.scanl stepWidth 0)[i + 1]'(by simp [List.length_scanl]; omega) := by
    intro i hi
    simp only [wL, srsWidthHalf, List.getElem_tail]
    rfl
  intro i hi
  have hstep := getElem_scanl_succ P 0 i hi
  have hwi : wL[i]'(by omega) = targetVal (i % 4) := hwL_get i (by omega)
  have hstep' : wL[i]'(by omega) =
      stepWidth ((P.scanl stepWidth 0)[i]'(by simp [List.length_scanl]; omega)) P[i] := by
    rw [hwL_scan i hi]
    exact hstep
  have hprev : (P.scanl stepWidth 0)[i]'(by simp [List.length_scanl]; omega) =
      if i = 0 then 0 else targetVal ((i - 1) % 4) := by
    cases i with
    | zero => simp [List.getElem_scanl]
    | succ j =>
      have hj : j < 2 * r := by omega
      rw [← hwL_scan j (by omega)]
      simp [hwL_get j hj]
  rw [hwi, hprev] at hstep'
  unfold stepWidth at hstep'
  rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
    hm | hm | hm | hm
  · have hpi : (if i = 0 then (0 : ℤ) else targetVal ((i - 1) % 4)) = 0 := by
      split_ifs with h0
      · rfl
      · have : (i - 1) % 4 = 3 := by omega
        rw [this]; rfl
    rw [hm, hpi] at hstep'
    have htv : targetVal 0 = 1 := rfl
    rw [htv] at hstep'
    split_ifs at hstep' with hodd <;> constructor <;> intro <;> omega
  · have hne : i ≠ 0 := by omega
    have hpi : (if i = 0 then (0 : ℤ) else targetVal ((i - 1) % 4)) = 1 := by
      rw [if_neg hne]
      have : (i - 1) % 4 = 0 := by omega
      rw [this]; rfl
    rw [hm, hpi] at hstep'
    have htv : targetVal 1 = 2 := rfl
    rw [htv] at hstep'
    split_ifs at hstep' with hodd <;> constructor <;> intro <;> omega
  · have hne : i ≠ 0 := by omega
    have hpi : (if i = 0 then (0 : ℤ) else targetVal ((i - 1) % 4)) = 2 := by
      rw [if_neg hne]
      have : (i - 1) % 4 = 1 := by omega
      rw [this]; rfl
    rw [hm, hpi] at hstep'
    have htv : targetVal 2 = 1 := rfl
    rw [htv] at hstep'
    split_ifs at hstep' with hodd <;> constructor <;> intro <;> omega
  · have hne : i ≠ 0 := by omega
    have hpi : (if i = 0 then (0 : ℤ) else targetVal ((i - 1) % 4)) = 1 := by
      rw [if_neg hne]
      have : (i - 1) % 4 = 2 := by omega
      rw [this]; rfl
    rw [hm, hpi] at hstep'
    have htv : targetVal 3 = 0 := rfl
    rw [htv] at hstep'
    split_ifs at hstep' with hodd <;> constructor <;> intro <;> omega

private def oddIdx (i : ℕ) : ℕ := 4 * (i / 2) + i % 2
private def evenIdx (i : ℕ) : ℕ := 4 * (i / 2) + i % 2 + 2

private lemma split_parity_lists_aux :
    ∀ n (L : List ℕ), L.length = 2 * n →
      (∀ i (hi : i < L.length), (L[i] % 2 = 1) ↔ i % 4 < 2) →
      let O := L.filter (fun j => decide (j % 2 = 1))
      let E := L.filter (fun j => decide (j % 2 = 0))
      E.length ≤ O.length ∧
        (2 ≤ n → 2 ≤ E.length) ∧
        (∀ t, 2 * t + 2 < O.length → 2 * t + 1 < E.length) ∧
        (∀ i (hi : i < O.length), ∃ h : oddIdx i < L.length, O[i] = L[oddIdx i]'h) ∧
        (∀ i (hi : i < E.length), ∃ h : evenIdx i < L.length, E[i] = L[evenIdx i]'h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen hpar
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at hlen ⊢
      omega
    · simp at hlen; omega
    · have ha : a % 2 = 1 := (hpar 0 (by simp)).2 (by decide)
      have hb : b % 2 = 1 := (hpar 1 (by simp)).2 (by decide)
      have hn : n = 1 := by simp at hlen; omega
      have ha1 : decide (a % 2 = 1) = true := by simp [ha]
      have hb1 : decide (b % 2 = 1) = true := by simp [hb]
      have ha0 : decide (a % 2 = 0) = false := by simp; omega
      have hb0 : decide (b % 2 = 0) = false := by simp; omega
      have hOeq : [a, b].filter (fun j => decide (j % 2 = 1)) = [a, b] := by
        simp [ha1, hb1]
      have hEeq : [a, b].filter (fun j => decide (j % 2 = 0)) = [] := by
        simp [ha0, hb0]
      rw [hOeq, hEeq]
      refine ⟨by simp, fun h => by omega, fun t ht => by simp at ht, ?_, fun i hi => by simp at hi⟩
      intro i hi
      rcases (show i = 0 ∨ i = 1 by simp at hi; omega) with rfl | rfl
      · exact ⟨by simp [oddIdx], rfl⟩
      · exact ⟨by simp [oddIdx], rfl⟩
    · simp at hlen; omega
    · have ha : a % 2 = 1 := (hpar 0 (by simp)).2 (by decide)
      have hb : b % 2 = 1 := (hpar 1 (by simp)).2 (by decide)
      have hc : c % 2 = 0 := by
        have h2 := (hpar 2 (by simp)).1
        have hc_eq : (a :: b :: c :: d :: rest)[2]'(by simp) = c := rfl
        rw [hc_eq] at h2
        omega
      have hd : d % 2 = 0 := by
        have h3 := (hpar 3 (by simp)).1
        have hd_eq : (a :: b :: c :: d :: rest)[3]'(by simp) = d := rfl
        rw [hd_eq] at h3
        omega
      have hn2 : 2 ≤ n := by simp at hlen; omega
      have hrest_len : rest.length = 2 * (n - 2) := by simp at hlen; omega
      have hrest_par : ∀ i (hi : i < rest.length), (rest[i] % 2 = 1) ↔ i % 4 < 2 := by
        intro i hi
        have h := hpar (i + 4) (by simp; omega)
        have hget : (a :: b :: c :: d :: rest)[i + 4]'(by simp; omega) = rest[i] := rfl
        rw [hget] at h
        have hm : (i + 4) % 4 = i % 4 := by omega
        rwa [hm] at h
      obtain ⟨hEO, _, hStep, hOrest, hErest⟩ := ih (n - 2) (by omega) rest hrest_len hrest_par
      have ha_ne : decide (a % 2 = 0) = false := by simp; omega
      have hb_ne : decide (b % 2 = 0) = false := by simp; omega
      have hc_ne : decide (c % 2 = 1) = false := by simp; omega
      have hd_ne : decide (d % 2 = 1) = false := by simp; omega
      have hOeq : (a :: b :: c :: d :: rest).filter (fun j => decide (j % 2 = 1)) =
          a :: b :: rest.filter (fun j => decide (j % 2 = 1)) := by
        simp [ha, hb, hc_ne, hd_ne]
      have hEeq : (a :: b :: c :: d :: rest).filter (fun j => decide (j % 2 = 0)) =
          c :: d :: rest.filter (fun j => decide (j % 2 = 0)) := by
        simp [hc, hd, ha_ne, hb_ne]
      rw [hOeq, hEeq]
      refine ⟨by simp; omega, fun _ => by simp, ?_, ?_, ?_⟩
      · intro t ht
        simp only [List.length_cons] at ht ⊢
        cases t with
        | zero => omega
        | succ t =>
          have := hStep t (by omega)
          omega
      · intro i hi
        cases i with
        | zero => exact ⟨by simp [oddIdx], rfl⟩
        | succ i =>
          cases i with
          | zero => exact ⟨by simp [oddIdx], rfl⟩
          | succ i =>
            simp only [List.length_cons] at hi
            obtain ⟨hidx, hval⟩ := hOrest i (by omega)
            have hodd : oddIdx (i + 2) = oddIdx i + 4 := by unfold oddIdx; omega
            refine ⟨by simp [hodd]; omega, ?_⟩
            simp only [List.getElem_cons_succ]
            rw [hval]
            simp [hodd]
      · intro i hi
        cases i with
        | zero => exact ⟨by simp [evenIdx], rfl⟩
        | succ i =>
          cases i with
          | zero => exact ⟨by simp [evenIdx], rfl⟩
          | succ i =>
            simp only [List.length_cons] at hi
            obtain ⟨hidx, hval⟩ := hErest i (by omega)
            have heven : evenIdx (i + 2) = evenIdx i + 4 := by unfold evenIdx; omega
            refine ⟨by simp [heven]; omega, ?_⟩
            simp only [List.getElem_cons_succ]
            rw [hval]
            simp [heven]

private lemma prefix_filter_eq_take (L : List ℕ) (p : ℕ → Bool)
    (hsort : L.Pairwise (· < ·))
    (hanti : ∀ x y, x ∈ L → y ∈ L → x ≤ y → p y = true → p x = true) :
    L.filter p = L.take (L.filter p).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    rcases hsort with ⟨hx_lt, hxs_sort⟩
    by_cases hpx : p x = true
    · have ih' := ih hxs_sort (fun a b ha hb => hanti a b (by simp [ha]) (by simp [hb]))
      rw [List.filter_cons, if_pos hpx, ih']
      simp
    · have hxs_empty : xs.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        by_contra hpy
        simp only [Bool.not_eq_true] at hpx
        have hxy : x ≤ y := Nat.le_of_lt (hx_lt y hy)
        have hpy' : p y = true := by
          cases h : p y <;> simp_all
        have := hanti x y (by simp) (by simp [hy]) hxy hpy'
        simp_all
      have hpx' : p x = false := by cases h : p x <;> simp_all
      simp [hpx', hxs_empty]

private lemma pairwise_lt_eq_of_mem_iff :
    ∀ (A B : List ℕ), A.Pairwise (· < ·) → B.Pairwise (· < ·) →
      (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
  intro A
  induction A with
  | nil =>
    intro B _ _ hmem
    cases B with
    | nil => rfl
    | cons b bs =>
      exfalso
      have := (hmem b).2 (by simp)
      simp at this
  | cons a as ih =>
    intro B hA hB hmem
    cases B with
    | nil =>
      exfalso
      have := (hmem a).1 (by simp)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at hA hB
      rcases hA with ⟨ha_lt, has⟩
      rcases hB with ⟨hb_lt, hbs⟩
      have hab : a = b := by
        have haB : a ∈ b :: bs := (hmem a).1 (by simp)
        have hbA : b ∈ a :: as := (hmem b).2 (by simp)
        rcases List.mem_cons.1 haB with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.1 hbA with rfl | hb_as
          · rfl
          · exfalso
            have h1 : b < a := hb_lt a ha_bs
            have h2 : a < b := ha_lt b hb_as
            omega
      subst hab
      congr 1
      apply ih bs has hbs
      intro z
      constructor
      · intro hz
        have hne : z ≠ a := by have := ha_lt z hz; omega
        have := (hmem z).1 (by simp [hz])
        simpa [hne] using this
      · intro hz
        have hne : z ≠ a := by have := hb_lt z hz; omega
        have := (hmem z).2 (by simp [hz])
        simpa [hne] using this

private lemma pairwise_lt_map_mul {K : ℕ} (hK : 0 < K) {L : List ℕ}
    (hL : L.Pairwise (· < ·)) : (L.map (K * ·)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact hL.imp (fun h => Nat.mul_lt_mul_of_pos_left h hK)

private lemma sigma_div_le_prod_primeFactors :
    ∀ m : ℕ, 1 ≤ m →
      (∑ d ∈ m.divisors, (d : ℚ)) / m ≤ ∏ q ∈ m.primeFactors, (q : ℚ) / (q - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      simp
    · set q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime hm1
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      set b := m.factorization q
      have hb_pos : 1 ≤ b := Nat.Prime.factorization_pos_of_dvd hq_prime (by omega) hq_dvd
      set m' := m / q ^ b
      have hm'_pos : 1 ≤ m' := Nat.ordCompl_pos q (by omega)
      have hq_pow_gt : 1 < q ^ b := one_lt_pow₀ hq_prime.one_lt (by omega)
      have hm_eq : q ^ b * m' = m := Nat.ordProj_mul_ordCompl_eq_self m q
      have hm'_lt : m' < m := by
        calc m' = 1 * m' := (one_mul m').symm
          _ < q ^ b * m' := Nat.mul_lt_mul_of_pos_right hq_pow_gt hm'_pos
          _ = m := hm_eq
      have hcop : Nat.Coprime (q ^ b) m' :=
        (Nat.coprime_ordCompl hq_prime (by omega)).pow_left b
      have hmult : (∑ d ∈ m.divisors, d) =
          (∑ d ∈ (q ^ b).divisors, d) * (∑ d ∈ m'.divisors, d) := by
        rw [← hm_eq]
        simpa [ArithmeticFunction.sigma_apply] using
          (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
      have hq_ndvd : ¬ q ∣ m' := Nat.not_dvd_ordCompl hq_prime (by omega)
      have hq_nmem : q ∉ m'.primeFactors := by
        simp [Nat.mem_primeFactors, hq_ndvd]
      have hpf : m.primeFactors = insert q m'.primeFactors := by
        rw [← hm_eq, Nat.primeFactors_mul (by positivity) (by omega)]
        rw [Nat.primeFactors_prime_pow (by omega) hq_prime]
        ext r
        simp
      have hpow_sum : (∑ d ∈ (q ^ b).divisors, (d : ℚ)) / (q ^ b : ℚ) ≤
          (q : ℚ) / (q - 1) := by
        have hdiv : ∑ d ∈ (q ^ b).divisors, d = ∑ j ∈ Finset.range (b + 1), q ^ j :=
          Nat.sum_divisors_prime_pow hq_prime
        have hgeom : (q - 1 : ℚ) * (∑ j ∈ Finset.range (b + 1), (q ^ j : ℚ)) =
            (q : ℚ) ^ (b + 1) - 1 := by
          clear ih
          induction b with
          | zero => simp
          | succ b ihb =>
            rw [Finset.sum_range_succ, mul_add, ihb, pow_succ]
            ring
        have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq_prime.two_le
        have hq1_pos : (0 : ℚ) < q - 1 := by linarith
        have hqb_pos : (0 : ℚ) < (q : ℚ) ^ b := by positivity
        have hnum_le : ((q : ℚ) ^ (b + 1) - 1) ≤ (q : ℚ) * (q : ℚ) ^ b := by
          rw [pow_succ']
          linarith
        have hcast : (∑ d ∈ (q ^ b).divisors, (d : ℚ)) =
            ∑ j ∈ Finset.range (b + 1), (q ^ j : ℚ) := by
          simpa using congrArg (Nat.cast (R := ℚ)) hdiv
        rw [hcast, div_le_div_iff₀ hqb_pos hq1_pos]
        calc (∑ j ∈ Finset.range (b + 1), (q ^ j : ℚ)) * (q - 1)
            = (q - 1) * (∑ j ∈ Finset.range (b + 1), (q ^ j : ℚ)) := mul_comm _ _
          _ = (q : ℚ) ^ (b + 1) - 1 := hgeom
          _ ≤ (q : ℚ) * (q : ℚ) ^ b := hnum_le
      have him := ih m' hm'_lt hm'_pos
      have hm_cast : (m : ℚ) = (q ^ b : ℚ) * (m' : ℚ) := by exact_mod_cast hm_eq.symm
      have hmult_q : (∑ d ∈ m.divisors, (d : ℚ)) =
          (∑ d ∈ (q ^ b).divisors, (d : ℚ)) * (∑ d ∈ m'.divisors, (d : ℚ)) := by
        simpa using congrArg (Nat.cast (R := ℚ)) hmult
      rw [hmult_q, hm_cast, mul_div_mul_comm, hpf, Finset.prod_insert hq_nmem]
      exact mul_le_mul hpow_sum him (by positivity) (by
        have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq_prime.two_le
        have hq1 : (0 : ℚ) < q - 1 := by linarith
        positivity)

private lemma prod_one_add_le_inv_sub :
    ∀ L : List ℚ, (∀ u ∈ L, 0 ≤ u) → L.sum < 1 →
      (L.map (1 + ·)).prod ≤ 1 / (1 - L.sum) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    simp
  | cons u us ih =>
    intro hnonneg hsum
    have hu : 0 ≤ u := hnonneg u (by simp)
    have hus_nn : ∀ v ∈ us, 0 ≤ v := fun v hv => hnonneg v (by simp [hv])
    have hus_sum_nn : 0 ≤ us.sum := List.sum_nonneg hus_nn
    simp only [List.sum_cons] at hsum
    have hus_lt : us.sum < 1 := by linarith
    have ih' := ih hus_nn hus_lt
    have hd1 : 0 < 1 - us.sum := by linarith
    have hd2 : 0 < 1 - (u + us.sum) := by linarith
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc (1 + u) * (us.map (1 + ·)).prod
        ≤ (1 + u) * (1 / (1 - us.sum)) := by
          exact mul_le_mul_of_nonneg_left ih' (by linarith)
      _ ≤ 1 / (1 - (u + us.sum)) := by
          rw [mul_one_div, div_le_div_iff₀ hd1 hd2]
          nlinarith

private lemma geom_fourth_sum (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 / 4 : ℚ) ^ k = (4 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_half_sum (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 4 : ℚ) ^ (j / 2) ≤ 8 / 3 := by
  have h2N : ∑ j ∈ Finset.range (2 * N), (1 / 4 : ℚ) ^ (j / 2) =
      2 * ∑ k ∈ Finset.range N, (1 / 4 : ℚ) ^ k := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h1 : (2 * N) / 2 = N := by omega
      have h2 : (2 * N + 1) / 2 = N := by omega
      rw [h1, h2]
      ring
  have hle : ∑ j ∈ Finset.range N, (1 / 4 : ℚ) ^ (j / 2) ≤
      ∑ j ∈ Finset.range (2 * N), (1 / 4 : ℚ) ^ (j / 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro j _ _; positivity
  calc ∑ j ∈ Finset.range N, (1 / 4 : ℚ) ^ (j / 2)
      ≤ 2 * ∑ k ∈ Finset.range N, (1 / 4 : ℚ) ^ k := h2N ▸ hle
    _ = 2 * ((4 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ N)) := by rw [geom_fourth_sum]
    _ ≤ 8 / 3 := by
      have : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ N := by positivity
      linarith

private lemma tail_sum_bound (L : List ℚ) (x : ℚ)
    (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4)
    (_hL0 : ∀ v ∈ L, 0 ≤ v)
    (hL : ∀ j (hj : j < L.length),
      L[j] ≤ (if j + 1 < L.length then x ^ (j / 2 + 2) / 3 else x ^ ((L.length + 2) / 2) / 3))
    (hL2 : 2 ≤ L.length) :
    L.sum ≤ (11 / 9 : ℚ) * x ^ 2 := by
  have hsum_eq : L.sum = ∑ j ∈ Finset.range L.length,
      if h : j < L.length then L[j]'h else 0 := by
    clear hL _hL0 hL2
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ']
      rw [add_comm a as.sum, ih]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      simp [hj]
  rw [hsum_eq]
  have hlast_exp : 2 ≤ (L.length + 2) / 2 := by omega
  have hx1 : x ≤ 1 := by linarith
  have hlast_pow : x ^ ((L.length + 2) / 2) ≤ x ^ 2 :=
    pow_le_pow_of_le_one hx0 hx1 hlast_exp
  calc ∑ j ∈ Finset.range L.length, (if h : j < L.length then L[j]'h else 0)
      ≤ ∑ j ∈ Finset.range L.length,
          (if j + 1 < L.length then x ^ (j / 2 + 2) / 3 else x ^ ((L.length + 2) / 2) / 3) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjl : j < L.length := Finset.mem_range.1 hj
        rw [dif_pos hjl]
        exact hL j hjl
    _ ≤ (∑ j ∈ Finset.range (L.length - 1), x ^ (j / 2 + 2) / 3) +
          x ^ ((L.length + 2) / 2) / 3 := by
        rw [show L.length = (L.length - 1) + 1 by omega, Finset.sum_range_succ]
        have hlt : ∀ j ∈ Finset.range (L.length - 1), j + 1 < (L.length - 1) + 1 := by
          intro j hj
          rw [Finset.mem_range] at hj
          omega
        rw [Finset.sum_congr rfl (fun j hj => if_pos (hlt j hj))]
        simp
    _ ≤ (x ^ 2 / 3) * (∑ j ∈ Finset.range (L.length - 1), (1 / 4 : ℚ) ^ (j / 2)) +
          x ^ 2 / 3 := by
        have hsum1 : ∑ j ∈ Finset.range (L.length - 1), x ^ (j / 2 + 2) / 3 ≤
            (x ^ 2 / 3) * ∑ j ∈ Finset.range (L.length - 1), (1 / 4 : ℚ) ^ (j / 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          rw [add_comm (j / 2) 2, pow_add]
          have hpow : x ^ (j / 2) ≤ (1 / 4 : ℚ) ^ (j / 2) := pow_le_pow_left₀ hx0 hx4 _
          have hnonneg : 0 ≤ x ^ 2 / 3 := by positivity
          calc x ^ 2 * x ^ (j / 2) / 3 = (x ^ 2 / 3) * x ^ (j / 2) := by ring
            _ ≤ (x ^ 2 / 3) * (1 / 4 : ℚ) ^ (j / 2) := mul_le_mul_of_nonneg_left hpow hnonneg
        linarith
    _ ≤ (x ^ 2 / 3) * (8 / 3) + x ^ 2 / 3 := by
        have hgh := geom_half_sum (L.length - 1)
        have hnonneg : 0 ≤ x ^ 2 / 3 := by positivity
        linarith [mul_le_mul_of_nonneg_left hgh hnonneg]
    _ = (11 / 9 : ℚ) * x ^ 2 := by ring

private lemma odd_growth_from_interleaving {K : ℕ} (hK_pos : 0 < K)
    {O E : List ℕ}
    (hO_sort : O.Pairwise (· < ·))
    (hE_ge2 : 2 ≤ E.length)
    (hEO_len : E.length ≤ O.length)
    (hE_mul : ∀ i (hi : i < E.length), E[i] = K * O[i]'(by omega))
    (hE_lt_O : ∀ t (ht : 2 * t + 2 < O.length),
      ∃ he_lt : 2 * t + 1 < E.length, E[2 * t + 1]'he_lt < O[2 * t + 2]'ht)
    (hp1_ge3 : 3 ≤ O[1]'(by omega)) :
    ∀ j, 2 ≤ j → ∀ hj : j < O.length, 3 * K ^ (j / 2) < O[j]'hj := by
  have hO_even : ∀ t, 1 ≤ t → ∀ ht : 2 * t < O.length, 3 * K ^ t < O[2 * t]'ht := by
    intro t
    induction t with
    | zero => intro h0; omega
    | succ t iht =>
      intro _ ht
      rcases eq_or_lt_of_le (show 0 ≤ t by omega) with ht0 | ht_pos
      · have h0 : t = 0 := by omega
        subst h0
        obtain ⟨he1, hlt⟩ := hE_lt_O 0 ht
        rw [hE_mul 1 he1] at hlt
        have h1 : 3 * K ^ 1 ≤ K * O[1]'(by omega) := by nlinarith
        exact lt_of_le_of_lt h1 hlt
      · have h2t_lt : 2 * t < O.length := by omega
        have h2t1_lt : 2 * t + 1 < O.length := by omega
        have hO_step : O[2 * t]'h2t_lt < O[2 * t + 1]'h2t1_lt :=
          (List.pairwise_iff_getElem.1 hO_sort) _ _ h2t_lt h2t1_lt (by omega)
        obtain ⟨he, hlt⟩ := hE_lt_O t ht
        rw [hE_mul (2 * t + 1) he] at hlt
        have ih_val := iht ht_pos h2t_lt
        have hK_mul : K * (3 * K ^ t) < K * O[2 * t + 1]'h2t1_lt :=
          Nat.mul_lt_mul_of_pos_left (lt_trans ih_val hO_step) hK_pos
        calc 3 * K ^ (t + 1) = K * (3 * K ^ t) := by rw [pow_succ']; ring
          _ < K * O[2 * t + 1]'h2t1_lt := hK_mul
          _ < O[2 * (t + 1)]'ht := hlt
  intro j hj2 hj
  have ht : 1 ≤ j / 2 := by omega
  have h2t : 2 * (j / 2) < O.length := by omega
  have hbase := hO_even (j / 2) ht h2t
  rcases Nat.even_or_odd j with ⟨t, _⟩ | ⟨t, _⟩
  · have hj_eq : 2 * (j / 2) = j := by omega
    simpa [hj_eq] using hbase
  · have hlt : 2 * (j / 2) < j := by omega
    have hstep := (List.pairwise_iff_getElem.1 hO_sort) _ _ h2t hj hlt
    exact lt_trans hbase hstep

private lemma prod_one_add_bound (K : ℕ) (hK_ge4 : 4 ≤ K) (Q : List ℕ)
    (hQ_nonlast : ∀ i (hi : i + 1 < Q.length), 3 * K ^ (i / 2 + 1) < Q[i]'(by omega))
    (hQ_last : ∀ (hs : 1 ≤ Q.length), 3 * K ^ (max 1 (Q.length / 2)) < Q[Q.length - 1]'(by omega)) :
    (1 - 1 / (K : ℚ)) * (Q.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod < 1 := by
  have hK_pos : 0 < K := by omega
  have hK_q : (4 : ℚ) ≤ K := by exact_mod_cast hK_ge4
  set x : ℚ := 1 / (K : ℚ)
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 4 := by
    unfold x
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hQ_all_gt3K : ∀ q ∈ Q, 3 * K < q := by
    intro q hq
    obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.1 hq
    rw [← hqi]
    by_cases hlast : i + 1 < Q.length
    · have hb := hQ_nonlast i hlast
      have : K ^ 1 ≤ K ^ (i / 2 + 1) := Nat.pow_le_pow_right hK_pos (by omega)
      nlinarith
    · have hi_last : i = Q.length - 1 := by omega
      subst hi_last
      have hb := hQ_last (by omega)
      have : K ^ 1 ≤ K ^ (max 1 (Q.length / 2)) :=
        Nat.pow_le_pow_right hK_pos (le_max_left 1 _)
      nlinarith
  have hfac_le : ∀ q ∈ Q, (1 : ℚ) + 1 / ((q : ℚ) - 1) ≤ 1 + x / 3 := by
    intro q hq
    have hq3K : (3 * K : ℕ) + 1 ≤ q := hQ_all_gt3K q hq
    have hq_q : (3 : ℚ) * K ≤ (q : ℚ) - 1 := by
      have : ((3 * K + 1 : ℕ) : ℚ) ≤ q := by exact_mod_cast hq3K
      push_cast at this
      linarith
    have hK3_pos : (0 : ℚ) < 3 * K := by linarith
    have hinv : 1 / ((q : ℚ) - 1) ≤ x / 3 := by
      unfold x
      rw [show 1 / (K : ℚ) / 3 = 1 / (3 * K) by ring]
      exact one_div_le_one_div_of_le hK3_pos hq_q
    linarith
  by_cases hs3 : Q.length ≤ 3
  · have hprod_le : (Q.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod ≤
        (1 + x / 3) ^ Q.length := by
      have h1 : (Q.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod ≤
          (Q.map (fun _ => 1 + x / 3)).prod := by
        clear hQ_nonlast hQ_last hs3
        induction Q with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.prod_cons]
          apply mul_le_mul
          · exact hfac_le a (by simp)
          · exact ih (fun q hq => hQ_all_gt3K q (by simp [hq])) (fun q hq => hfac_le q (by simp [hq]))
          · apply List.prod_nonneg
            intro v hv
            rw [List.mem_map] at hv
            rcases hv with ⟨q, hq, rfl⟩
            have hq_gt : 3 * K < q := hQ_all_gt3K q (by simp [hq])
            have h12 : (12 : ℚ) < q := by exact_mod_cast (by omega : 12 < q)
            have hsub : (0 : ℚ) < (q : ℚ) - 1 := by linarith
            positivity
          · linarith
      simpa [List.map_const', List.prod_replicate] using h1
    have hpow3 : (1 + x / 3) ^ Q.length ≤ (1 + x / 3) ^ 3 :=
      pow_le_pow_right₀ (by linarith) hs3
    have hcalc : (1 - x) * (1 + x / 3) ^ 3 < 1 := by
      have : (1 - x) * (1 + x / 3) ^ 3 =
          1 - (2 / 3 : ℚ) * x ^ 2 - (8 / 27 : ℚ) * x ^ 3 - (1 / 27 : ℚ) * x ^ 4 := by ring
      rw [this]
      have h1 : 0 < x ^ 2 := by positivity
      have h2 : 0 ≤ x ^ 3 := by positivity
      have h3 : 0 ≤ x ^ 4 := by positivity
      linarith
    calc (1 - x) * (Q.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod
        ≤ (1 - x) * (1 + x / 3) ^ Q.length :=
          mul_le_mul_of_nonneg_left hprod_le (by linarith)
      _ ≤ (1 - x) * (1 + x / 3) ^ 3 :=
          mul_le_mul_of_nonneg_left hpow3 (by linarith)
      _ < 1 := hcalc
  · have hs4 : 4 ≤ Q.length := by omega
    set q0 := Q[0]'(by omega)
    set q1 := Q[1]'(by omega)
    set Qt := Q.drop 2
    have hQ_split : Q = q0 :: q1 :: Qt := by
      have h1 : Q = Q.take 2 ++ Q.drop 2 := (List.take_append_drop 2 Q).symm
      have htake : Q.take 2 = [q0, q1] := by
        apply List.ext_getElem
        · simp [List.length_take]; omega
        · intro i hi1 hi2
          rcases (show i = 0 ∨ i = 1 by simp at hi2; omega) with rfl | rfl
          · simp [q0]
          · simp [q1]
      rw [htake] at h1
      exact h1
    have hprod_split : (Q.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod =
        ((1 : ℚ) + 1 / ((q0 : ℚ) - 1)) * ((1 : ℚ) + 1 / ((q1 : ℚ) - 1)) *
          (Qt.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod := by
      nth_rw 1 [hQ_split]
      simp [mul_assoc]
    have hf0 : (1 : ℚ) + 1 / ((q0 : ℚ) - 1) ≤ 1 + x / 3 := hfac_le q0 (List.getElem_mem _)
    have hf1 : (1 : ℚ) + 1 / ((q1 : ℚ) - 1) ≤ 1 + x / 3 := hfac_le q1 (List.getElem_mem _)
    have hqt_len : Qt.length = Q.length - 2 := by simp [Qt, List.length_drop]
    set ulist := Qt.map (fun q : ℕ => (1 : ℚ) / ((q : ℚ) - 1))
    have hu_nn : ∀ v ∈ ulist, 0 ≤ v := by
      intro v hv
      rw [List.mem_map] at hv
      rcases hv with ⟨q, hq, rfl⟩
      have hq3K : 3 * K < q := hQ_all_gt3K q (List.mem_of_mem_drop hq)
      have h12 : (12 : ℚ) < q := by exact_mod_cast (by omega : 12 < q)
      have hsub : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      positivity
    have hu_len : ulist.length = Q.length - 2 := by simp [ulist, hqt_len]
    have hu_bound : ∀ j (hj : j < ulist.length),
        ulist[j] ≤ (if j + 1 < ulist.length then x ^ (j / 2 + 2) / 3
          else x ^ ((ulist.length + 2) / 2) / 3) := by
      intro j hj
      have hj_qt : j < Qt.length := by omega
      have hget_u : ulist[j] = (1 : ℚ) / ((Qt[j]'hj_qt : ℚ) - 1) := by
        simp [ulist, List.getElem_map]
      have hget_qt : Qt[j]'hj_qt = Q[j + 2]'(by rw [hqt_len] at hj_qt; omega) := by
        simp [Qt, List.getElem_drop, add_comm]
      rw [hget_u, hget_qt]
      by_cases hlast : j + 1 < ulist.length
      · rw [if_pos hlast]
        have hQ_lt : j + 2 + 1 < Q.length := by rw [hu_len] at hlast; omega
        have hb := hQ_nonlast (j + 2) hQ_lt
        have hexp : (j + 2) / 2 + 1 = j / 2 + 2 := by omega
        rw [hexp] at hb
        have hq_ge : (3 * K ^ (j / 2 + 2) + 1 : ℕ) ≤ Q[j + 2]'(by omega) := hb
        have hq_q : (3 : ℚ) * (K : ℚ) ^ (j / 2 + 2) ≤ (Q[j + 2]'(by omega) : ℚ) - 1 := by
          have : ((3 * K ^ (j / 2 + 2) + 1 : ℕ) : ℚ) ≤ Q[j + 2]'(by omega) := by
            exact_mod_cast hq_ge
          push_cast at this
          linarith
        have hden_pos : (0 : ℚ) < 3 * (K : ℚ) ^ (j / 2 + 2) := by positivity
        calc (1 : ℚ) / ((Q[j + 2]'(by omega) : ℚ) - 1)
            ≤ 1 / (3 * (K : ℚ) ^ (j / 2 + 2)) :=
              one_div_le_one_div_of_le hden_pos hq_q
          _ = x ^ (j / 2 + 2) / 3 := by
              unfold x; rw [one_div_pow]; ring
      · rw [if_neg hlast]
        have hj_eq : j + 2 = Q.length - 1 := by rw [hu_len] at hj hlast; omega
        have hlen_eq : (ulist.length + 2) / 2 = max 1 (Q.length / 2) := by
          rw [hu_len]; omega
        rw [hlen_eq]
        have hb := hQ_last (by omega)
        have hq_ge : (3 * K ^ (max 1 (Q.length / 2)) + 1 : ℕ) ≤ Q[Q.length - 1]'(by omega) := hb
        have hq_q : (3 : ℚ) * (K : ℚ) ^ (max 1 (Q.length / 2)) ≤
            (Q[Q.length - 1]'(by omega) : ℚ) - 1 := by
          have : ((3 * K ^ (max 1 (Q.length / 2)) + 1 : ℕ) : ℚ) ≤
              Q[Q.length - 1]'(by omega) := by exact_mod_cast hq_ge
          push_cast at this
          linarith
        have hden_pos : (0 : ℚ) < 3 * (K : ℚ) ^ (max 1 (Q.length / 2)) := by positivity
        have hidx_eq : Q[j + 2]'(by omega) = Q[Q.length - 1]'(by omega) := by congr 1
        rw [hidx_eq]
        calc (1 : ℚ) / ((Q[Q.length - 1]'(by omega) : ℚ) - 1)
            ≤ 1 / (3 * (K : ℚ) ^ (max 1 (Q.length / 2))) :=
              one_div_le_one_div_of_le hden_pos hq_q
          _ = x ^ (max 1 (Q.length / 2)) / 3 := by
              unfold x; rw [one_div_pow]; ring
    have hsum_le := tail_sum_bound ulist x hx_pos.le hx_le hu_nn hu_bound (by omega)
    have hsum_lt1 : ulist.sum < 1 := by
      have : x ^ 2 ≤ (1 / 4 : ℚ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le 2
      linarith
    have hprod_tail := prod_one_add_le_inv_sub ulist hu_nn hsum_lt1
    have hmap_u : Qt.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1)) =
        ulist.map (1 + ·) := by
      simp [ulist, List.map_map, Function.comp_def]
    have htail_le : (Qt.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod ≤
        1 / (1 - (11 / 9 : ℚ) * x ^ 2) := by
      rw [hmap_u]
      refine le_trans hprod_tail ?_
      apply one_div_le_one_div_of_le
      · have : x ^ 2 ≤ (1 / 4 : ℚ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le 2
        linarith
      · linarith
    have hden_pos : 0 < 1 - (11 / 9 : ℚ) * x ^ 2 := by
      have : x ^ 2 ≤ (1 / 4 : ℚ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le 2
      linarith
    have h12_nn : 0 ≤ (1 : ℚ) + 1 / ((q0 : ℚ) - 1) := by
      have h12 : (12 : ℚ) < q0 := by
        have : 3 * K < q0 := hQ_all_gt3K q0 (List.getElem_mem _)
        exact_mod_cast (by omega : 12 < q0)
      have hsub : (0 : ℚ) < (q0 : ℚ) - 1 := by linarith
      positivity
    have h23_nn : 0 ≤ (1 : ℚ) + 1 / ((q1 : ℚ) - 1) := by
      have h12 : (12 : ℚ) < q1 := by
        have : 3 * K < q1 := hQ_all_gt3K q1 (List.getElem_mem _)
        exact_mod_cast (by omega : 12 < q1)
      have hsub : (0 : ℚ) < (q1 : ℚ) - 1 := by linarith
      positivity
    have hqt_nn : 0 ≤ (Qt.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod := by
      apply List.prod_nonneg
      intro v hv
      rw [List.mem_map] at hv
      rcases hv with ⟨q, hq, rfl⟩
      have h12 : (12 : ℚ) < q := by
        have : 3 * K < q := hQ_all_gt3K q (List.mem_of_mem_drop hq)
        exact_mod_cast (by omega : 12 < q)
      have hsub : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      positivity
    have hfinal : (1 - x) * ((1 + x / 3) ^ 2 * (1 / (1 - (11 / 9 : ℚ) * x ^ 2))) < 1 := by
      rw [← mul_assoc, mul_one_div, div_lt_one hden_pos]
      have hdiff : (1 - (11 / 9 : ℚ) * x ^ 2) - (1 - x) * (1 + x / 3) ^ 2 =
          (x / 9) * (3 - 6 * x + x ^ 2) := by ring
      have hpos : 0 < (x / 9) * (3 - 6 * x + x ^ 2) := by
        have : 0 < 3 - 6 * x + x ^ 2 := by nlinarith
        positivity
      linarith
    calc (1 - x) * (Q.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod
        = (1 - x) * (((1 : ℚ) + 1 / ((q0 : ℚ) - 1)) * ((1 : ℚ) + 1 / ((q1 : ℚ) - 1)) *
            (Qt.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod) := by
          rw [hprod_split]
      _ ≤ (1 - x) * ((1 + x / 3) ^ 2 * (1 / (1 - (11 / 9 : ℚ) * x ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply mul_le_mul _ htail_le hqt_nn (by positivity)
          rw [sq]
          exact mul_le_mul hf0 hf1 h23_nn (by linarith)
      _ < 1 := hfinal

theorem main_proof :
    ∀ k : ℕ, 1 ≤ k → IsTargetWidthPattern (srsWidthPattern k) →
      2 * k < ∑ d ∈ k.divisors, d ∧ 3 * (∑ d ∈ k.divisors, d) < 8 * k := by
  intro k hk ⟨r, hr, hp⟩
  obtain ⟨P, hP_def⟩ : ∃ P, P = srsPositions k := ⟨srsPositions k, rfl⟩
  have hP_mem_iff : ∀ j, j ∈ P ↔
      1 ≤ j ∧ j * (j + 1) ≤ 2 * k ∧ (if j % 2 = 1 then j ∣ k else j ∣ (k - j / 2)) := by
    intro j; rw [hP_def]; exact mem_srsPositions
  have hP_len : P.length = 2 * r := hP_def ▸ (positions_length_and_parity hk hr hp).1
  have hP_par : ∀ i (hi : i < P.length), (P[i] % 2 = 1) ↔ i % 4 < 2 := by
    intro i hi; subst hP_def; exact (positions_length_and_parity hk hr hp).2 i hi
  have hP_sort : P.Pairwise (· < ·) := hP_def ▸ pairwise_srsPositions k
  have h1_P : 1 ∈ P := hP_def ▸ one_mem_srsPositions hk

  obtain ⟨O, hO_def⟩ : ∃ O, O = P.filter (fun j => decide (j % 2 = 1)) := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E, E = P.filter (fun j => decide (j % 2 = 0)) := ⟨_, rfl⟩
  have hsplit := split_parity_lists_aux r P hP_len hP_par
  rw [← hO_def, ← hE_def] at hsplit
  obtain ⟨hEO_len, hE_ge2_fn, hEO_step, hO_get, hE_get⟩ := hsplit
  have hE_ge2 : 2 ≤ E.length := hE_ge2_fn hr
  have hO_ge2 : 2 ≤ O.length := le_trans hE_ge2 hEO_len
  have hO_sort : O.Pairwise (· < ·) := hO_def ▸ hP_sort.filter _
  have hE_sort : E.Pairwise (· < ·) := hE_def ▸ hP_sort.filter _

  set a := k.factorization 2
  set u := k / 2 ^ a
  have hka : 2 ^ a * u = k := Nat.ordProj_mul_ordCompl_eq_self k 2
  have hu_pos : 1 ≤ u := Nat.ordCompl_pos 2 (by omega)
  have hu_ndvd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hu_odd : u % 2 = 1 := by omega
  set K := 2 ^ (a + 1)
  have hK_pos : 0 < K := by positivity
  have h2k_eq : 2 * k = K * u := by
    calc 2 * k = 2 * (2 ^ a * u) := by rw [hka]
      _ = 2 ^ (a + 1) * u := by rw [pow_succ']; ring

  have hO_mem_iff : ∀ j, j ∈ O ↔ j ∈ P ∧ j % 2 = 1 := by
    intro j; rw [hO_def, List.mem_filter, decide_eq_true_eq]
  have hE_mem_iff : ∀ j, j ∈ E ↔ j ∈ P ∧ j % 2 = 0 := by
    intro j; rw [hE_def, List.mem_filter, decide_eq_true_eq]

  -- Show E = (O.take E.length).map (K * ·)
  have hE_map : E = (O.take E.length).map (K * ·) := by
    set S := O.filter (fun d => decide ((K * d) * (K * d + 1) ≤ 2 * k))
    have hS_anti : ∀ x y, x ∈ O → y ∈ O → x ≤ y →
        decide ((K * y) * (K * y + 1) ≤ 2 * k) = true →
        decide ((K * x) * (K * x + 1) ≤ 2 * k) = true := by
      intro x y _ _ hxy hy
      simp only [decide_eq_true_eq] at hy ⊢
      have h1 : K * x ≤ K * y := Nat.mul_le_mul_left K hxy
      exact le_trans (Nat.mul_le_mul h1 (Nat.add_le_add_right h1 1)) hy
    have hS_take : S = O.take S.length := prefix_filter_eq_take O _ hO_sort hS_anti
    have hE_eq_S : E = S.map (K * ·) := by
      apply pairwise_lt_eq_of_mem_iff E (S.map (K * ·)) hE_sort
        (pairwise_lt_map_mul hK_pos (hO_sort.filter _))
      intro x
      simp only [S, List.mem_map, List.mem_filter, decide_eq_true_eq, hE_mem_iff, hO_mem_iff]
      constructor
      · rintro ⟨hxP, hxe⟩
        rw [hP_mem_iff] at hxP
        rcases hxP with ⟨hx1, hx2, hx3⟩
        rw [if_neg (by omega)] at hx3
        obtain ⟨d, hd_dvd, rfl⟩ := (even_dvd_iff hka.symm hu_odd hx1 hx2 hxe).1 hx3
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hu_pos
        have hd_odd : d % 2 = 1 := by
          have h2 : ¬ 2 ∣ d := fun h => hu_ndvd (dvd_trans h hd_dvd)
          omega
        have hd_mul : d * (d + 1) ≤ 2 * k := by
          have hle : d ≤ K * d := Nat.le_mul_of_pos_left d hK_pos
          exact le_trans (Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)) hx2
        have hd_k : d ∣ k := dvd_trans hd_dvd ⟨2 ^ a, by rw [← hka, mul_comm]⟩
        have hdP : d ∈ P := (hP_mem_iff d).2 ⟨hd_pos, hd_mul, by simp [hd_odd, hd_k]⟩
        exact ⟨d, ⟨⟨hdP, hd_odd⟩, hx2⟩, rfl⟩
      · rintro ⟨d, ⟨⟨hdP, hd_odd⟩, hKd2⟩, rfl⟩
        rw [hP_mem_iff] at hdP
        rcases hdP with ⟨hd1, _, hd3⟩
        rw [if_pos hd_odd] at hd3
        have hd_u : d ∣ u := by
          have hcop : Nat.Coprime d (2 ^ a) :=
            (Nat.coprime_two_right.2 (Nat.odd_iff.2 hd_odd)).pow_right a
          exact hcop.dvd_of_dvd_mul_left (hka.symm ▸ hd3)
        have hKd1 : 1 ≤ K * d := Nat.succ_le_of_lt (Nat.mul_pos hK_pos hd1)
        have hKde : (K * d) % 2 = 0 := by
          simp [K, pow_succ', Nat.mul_mod]
        have hKd3 : (K * d) ∣ (k - (K * d) / 2) :=
          (even_dvd_iff hka.symm hu_odd hKd1 hKd2 hKde).2 ⟨d, hd_u, rfl⟩
        exact ⟨(hP_mem_iff (K * d)).2 ⟨hKd1, hKd2, by simp [hKde, hKd3]⟩, hKde⟩
    have hlen_SE : S.length = E.length := by
      rw [hE_eq_S, List.length_map]
    have h1 : E = (O.take S.length).map (K * ·) :=
      hE_eq_S.trans (congrArg (List.map (K * ·)) hS_take)
    rwa [hlen_SE] at h1

  have hE_get_mul : ∀ i (hi : i < E.length), E[i] = K * O[i]'(by omega) := by
    intro i hi
    have hi_map : i < ((O.take E.length).map (K * ·)).length := by
      simp [List.length_map, List.length_take]
      omega
    have h := congrArg (fun L => L[i]?) hE_map
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi_map,
      List.getElem_map, List.getElem_take] at h
    exact Option.some.inj h

  -- O[0] = 1
  have hO0 : O[0] = 1 := by
    obtain ⟨h0, hval⟩ := hO_get 0 (by omega)
    have hodd0 : oddIdx 0 = 0 := rfl
    have hP0 : P[0]'(by omega) = 1 := by
      obtain ⟨j, hj, hPj⟩ := List.mem_iff_getElem.1 h1_P
      have hle1 : 1 ≤ P[0]'(by omega) := ((hP_mem_iff _).1 (List.getElem_mem _)).1
      have hle2 : P[0]'(by omega) ≤ P[j]'hj := by
        cases j with
        | zero => exact le_rfl
        | succ j => exact Nat.le_of_lt ((List.pairwise_iff_getElem.1 hP_sort) 0 (j + 1) (by omega) hj (by omega))
      omega
    rw [hval]
    simpa [hodd0] using hP0

  -- P interleaving bounds
  have hO_lt_E : ∀ t (ht : 2 * t + 1 < E.length),
      O[2 * t + 1]'(by omega) < E[2 * t]'(by omega) := by
    intro t ht
    obtain ⟨ho, hvo⟩ := hO_get (2 * t + 1) (by omega)
    obtain ⟨he, hve⟩ := hE_get (2 * t) (by omega)
    rw [hvo, hve]
    apply (List.pairwise_iff_getElem.1 hP_sort) _ _ ho he
    unfold oddIdx evenIdx
    omega

  have hE_lt_O : ∀ t (ht : 2 * t + 2 < O.length),
      ∃ he_lt : 2 * t + 1 < E.length, E[2 * t + 1]'he_lt < O[2 * t + 2]'ht := by
    intro t ht
    have hE_len_t : 2 * t + 1 < E.length := hEO_step t ht
    obtain ⟨ho, hvo⟩ := hO_get (2 * t + 2) ht
    obtain ⟨he, hve⟩ := hE_get (2 * t + 1) hE_len_t
    refine ⟨hE_len_t, ?_⟩
    rw [hvo, hve]
    apply (List.pairwise_iff_getElem.1 hP_sort) _ _ he ho
    unfold evenIdx oddIdx
    omega

  -- p1 = O[1] = u.minFac, p1 < K, a >= 1, K >= 4
  have hO1_lt_K : O[1]'(by omega) < K := by
    have hlt := hO_lt_E 0 (by omega)
    rw [hE_get_mul 0 (by omega), hO0, mul_one] at hlt
    exact hlt
  have hO0_lt_O1 : 1 < O[1]'(by omega) := by
    have h01 := (List.pairwise_iff_getElem.1 hO_sort) 0 1 (by omega) (by omega) (by omega)
    omega
  have hK_ge4 : 4 ≤ K := by
    have ha1 : 1 ≤ a := by
      by_contra ha0
      have h0 : a = 0 := by omega
      have hK2 : K = 2 := by simp [K, h0]
      omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hO1_dvd_u : O[1]'(by omega) ∣ u := by
    have hmem := (hO_mem_iff (O[1]'(by omega))).1 (List.getElem_mem _)
    have hodd : O[1]'(by omega) % 2 = 1 := hmem.2
    have hP_mem := (hP_mem_iff (O[1]'(by omega))).1 hmem.1
    have hdvd : O[1]'(by omega) ∣ k := by simpa [hodd] using hP_mem.2.2
    have hcop : Nat.Coprime (O[1]'(by omega)) (2 ^ a) :=
      (Nat.coprime_two_right.2 (Nat.odd_iff.2 hodd)).pow_right a
    exact hcop.dvd_of_dvd_mul_left (hka.symm ▸ hdvd)
  have hu_gt1 : 1 < u := by
    have := Nat.le_of_dvd hu_pos hO1_dvd_u
    omega
  set p1 := u.minFac
  have hp1_prime : p1.Prime := Nat.minFac_prime (by omega)
  have hp1_dvd_u : p1 ∣ u := Nat.minFac_dvd u
  have hp1_odd : p1 % 2 = 1 := by
    rcases hp1_prime.eq_two_or_odd with h2 | hodd
    · exfalso; exact hu_ndvd (h2 ▸ hp1_dvd_u)
    · exact hodd
  have hp1_ge3 : 3 ≤ p1 := by
    have := hp1_prime.two_le
    omega
  have hp1_eq_O1 : p1 = O[1]'(by omega) := by
    have hp1_le_O1 : p1 ≤ O[1]'(by omega) :=
      Nat.minFac_le_of_dvd (by omega) hO1_dvd_u
    have hO1_mem : O[1]'(by omega) ∈ P := ((hO_mem_iff _).1 (List.getElem_mem _)).1
    have hO1_mul := ((hP_mem_iff _).1 hO1_mem).2.1
    have hp1_mul : p1 * (p1 + 1) ≤ 2 * k := by nlinarith
    have hp1_k : p1 ∣ k := dvd_trans hp1_dvd_u ⟨2 ^ a, by rw [← hka, mul_comm]⟩
    have hp1_O : p1 ∈ O :=
      (hO_mem_iff p1).2 ⟨(hP_mem_iff p1).2 ⟨hp1_prime.one_lt.le, hp1_mul, by simp [hp1_odd, hp1_k]⟩, hp1_odd⟩
    obtain ⟨j, hj, hOj⟩ := List.mem_iff_getElem.1 hp1_O
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have : j = 0 := by omega
      subst this
      rw [hO0] at hOj
      omega
    have hO1_le : O[1]'(by omega) ≤ O[j]'hj := by
      rcases Nat.eq_or_lt_of_le hj_pos with rfl | hj1
      · exact le_rfl
      · exact Nat.le_of_lt ((List.pairwise_iff_getElem.1 hO_sort) 1 j (by omega) hj hj1)
    omega

  have hp1_lt_K : p1 < K := hp1_eq_O1 ▸ hO1_lt_K

  -- p1^2 does not divide u
  have hp1_sq_ndvd : ¬ p1 ^ 2 ∣ u := by
    intro hsq
    have hsq_lt : p1 ^ 2 < K * p1 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right hp1_lt_K (by omega)
    have hE1_mem : E[1]'(by omega) ∈ P := ((hE_mem_iff _).1 (List.getElem_mem _)).1
    have hE1_eq : E[1]'(by omega) = K * p1 := by
      rw [hE_get_mul 1 (by omega), ← hp1_eq_O1]
    have hE1_mul : (K * p1) * (K * p1 + 1) ≤ 2 * k := by
      rw [← hE1_eq]
      exact ((hP_mem_iff _).1 hE1_mem).2.1
    have hsq_mul : p1 ^ 2 * (p1 ^ 2 + 1) ≤ 2 * k := by
      have hle1 : p1 ^ 2 ≤ K * p1 := le_of_lt hsq_lt
      exact le_trans (Nat.mul_le_mul hle1 (Nat.add_le_add_right hle1 1)) hE1_mul
    have hsq_odd : p1 ^ 2 % 2 = 1 := by simp [sq, Nat.mul_mod, hp1_odd]
    have hsq_k : p1 ^ 2 ∣ k := dvd_trans hsq ⟨2 ^ a, by rw [← hka, mul_comm]⟩
    have hsq_ge1 : 1 ≤ p1 ^ 2 := by nlinarith [hp1_ge3]
    have hsq_P : p1 ^ 2 ∈ P :=
      (hP_mem_iff _).2 ⟨hsq_ge1, hsq_mul, by simp [hsq_odd, hsq_k]⟩
    obtain ⟨idx, hidx, hPidx⟩ := List.mem_iff_getElem.1 hsq_P
    obtain ⟨ho1, hvo1⟩ := hO_get 1 (by omega)
    obtain ⟨he0, hve0⟩ := hE_get 0 (by omega)
    obtain ⟨he1, hve1⟩ := hE_get 1 (by omega)
    have hP1 : P[oddIdx 1]'ho1 = p1 := by rw [← hvo1, ← hp1_eq_O1]
    have hP3 : P[evenIdx 1]'he1 = K * p1 := by rw [← hve1, hE1_eq]
    have hp1_lt_sq : p1 < p1 ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right (by omega) (by omega)
    have h1_lt_idx : oddIdx 1 < idx := by
      by_contra hle
      have hge := Nat.le_of_not_lt hle
      rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · have hPeq : P[idx]'hidx = P[oddIdx 1]'ho1 := by simp [heq]
        rw [hP1, hPidx] at hPeq
        omega
      · have hlt2 := (List.pairwise_iff_getElem.1 hP_sort) idx (oddIdx 1) hidx ho1 hlt
        rw [hPidx, hP1] at hlt2
        omega
    have hidx_lt_3 : idx < evenIdx 1 := by
      by_contra hle
      have hge := Nat.le_of_not_lt hle
      rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · have hPeq : P[idx]'hidx = P[evenIdx 1]'he1 := by simp [heq]
        rw [hP3, hPidx] at hPeq
        omega
      · have hlt2 := (List.pairwise_iff_getElem.1 hP_sort) (evenIdx 1) idx he1 hidx hlt
        rw [hPidx, hP3] at hlt2
        omega
    have hidx2 : idx = evenIdx 0 := by
      have h1v : oddIdx 1 = 1 := rfl
      have h3v : evenIdx 1 = 3 := rfl
      have h2v : evenIdx 0 = 2 := rfl
      omega
    have hP2_even : (P[evenIdx 0]'he0) % 2 = 0 := by
      rw [← hve0]
      exact ((hE_mem_iff _).1 (List.getElem_mem _)).2
    have hPeq2 : P[idx]'hidx = P[evenIdx 0]'he0 := by simp [hidx2]
    rw [← hPeq2, hPidx] at hP2_even
    omega

  -- u = p1 * m, m >= 2, coprime
  set m := u / p1
  have hum : p1 * m = u := Nat.mul_div_cancel' hp1_dvd_u
  have hm_ge2 : 2 ≤ m := by
    have hE1_mem : E[1]'(by omega) ∈ P := ((hE_mem_iff _).1 (List.getElem_mem _)).1
    have hE1_eq : E[1]'(by omega) = K * p1 := by
      rw [hE_get_mul 1 (by omega), ← hp1_eq_O1]
    have hE1_mul : (K * p1) * (K * p1 + 1) ≤ 2 * k := by
      rw [← hE1_eq]
      exact ((hP_mem_iff _).1 hE1_mem).2.1
    rw [h2k_eq, ← hum] at hE1_mul
    have h2_lt : 2 < K * p1 + 1 := by nlinarith [hK_ge4, hp1_ge3]
    have hlt1 : K * p1 * 2 < K * p1 * (K * p1 + 1) :=
      Nat.mul_lt_mul_of_pos_left h2_lt (Nat.mul_pos hK_pos (by omega))
    have hlt2 : K * p1 * 2 < K * p1 * m := by
      calc K * p1 * 2 < K * p1 * (K * p1 + 1) := hlt1
        _ ≤ K * (p1 * m) := hE1_mul
        _ = K * p1 * m := by ring
    have h2m : 2 < m := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  have hm_pos : 1 ≤ m := by omega
  have hp1_ndvd_m : ¬ p1 ∣ m := by
    intro hdvd
    apply hp1_sq_ndvd
    rcases hdvd with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [← hum, hw]
    ring
  have hcop_p1_m : Nat.Coprime p1 m :=
    hp1_prime.coprime_iff_not_dvd.2 hp1_ndvd_m

  -- Shared sigma_2a and sigma_k helpers
  have hcop_2a_u : Nat.Coprime (2 ^ a) u :=
    (Nat.coprime_two_left.2 (Nat.odd_iff.2 hu_odd)).pow_left a
  have hsigma_2a : ∑ d ∈ (2 ^ a).divisors, d = K - 1 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    have hgeom : (2 - 1) * ∑ j ∈ Finset.range (a + 1), 2 ^ j = 2 ^ (a + 1) - 1 := by
      clear hO_get hE_get hE_map hO_lt_E hE_lt_O
      induction a with
      | zero => simp
      | succ a iha =>
        rw [Finset.sum_range_succ, mul_add, iha, pow_succ]
        omega
    simpa [K] using hgeom

  -- Part 1: 2 * k < ∑ d ∈ k.divisors, d
  have h_lower : 2 * k < ∑ d ∈ k.divisors, d := by
    have hsigma_k : ∑ d ∈ k.divisors, d =
        (∑ d ∈ (2 ^ a).divisors, d) * (∑ d ∈ u.divisors, d) := by
      rw [← hka]
      simpa [ArithmeticFunction.sigma_apply] using
        (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_2a_u
    have hsub : ({1, m, u} : Finset ℕ) ⊆ u.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.one_mem_divisors.2 (by omega)
      · exact Nat.mem_divisors.2 ⟨⟨p1, by rw [← hum, mul_comm]⟩, by omega⟩
      · exact Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩
    have hm_lt_u : m < u := by
      rw [← hum]
      have : 1 * m < p1 * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
      omega
    have hsigma_u : 1 + m + u ≤ ∑ d ∈ u.divisors, d := by
      calc 1 + m + u = ∑ x ∈ ({1, m, u} : Finset ℕ), x := by
            rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
              Finset.sum_singleton]
            ring
        _ ≤ ∑ d ∈ u.divisors, d := Finset.sum_le_sum_of_subset hsub
    rw [hsigma_k, hsigma_2a]
    have h1 : p1 ≤ K - 1 := by omega
    have h2 : p1 * m ≤ (K - 1) * m := Nat.mul_le_mul_right m h1
    have hK_eq : K = (K - 1) + 1 := by omega
    have hlt_prod : 2 * k < (K - 1) * (1 + m + p1 * m) := by
      calc 2 * k = K * (p1 * m) := by rw [h2k_eq, ← hum]
        _ = ((K - 1) + 1) * (p1 * m) := by nth_rw 1 [hK_eq]
        _ = (K - 1) * (p1 * m) + p1 * m := by ring
        _ < (K - 1) * (p1 * m) + (K - 1) * m + (K - 1) := by omega
        _ = (K - 1) * (1 + m + p1 * m) := by ring
    calc 2 * k < (K - 1) * (1 + m + p1 * m) := hlt_prod
      _ ≤ (K - 1) * (∑ d ∈ u.divisors, d) := by
        apply Nat.mul_le_mul_left
        linarith [hum]

  -- Growth bound on O[j] for 2 <= j < O.length
  have hO_growth : ∀ j, 2 ≤ j → ∀ hj : j < O.length, 3 * K ^ (j / 2) < O[j]'hj :=
    odd_growth_from_interleaving hK_pos hO_sort hE_ge2 hEO_len hE_get_mul hE_lt_O
      (by rw [← hp1_eq_O1]; exact hp1_ge3)

  -- Prime factors of m
  obtain ⟨Q, hQ_def⟩ : ∃ Q, Q = m.primeFactors.sort (· ≤ ·) := ⟨_, rfl⟩
  have hQ_nodup : Q.Nodup := hQ_def ▸ Finset.sort_nodup m.primeFactors (· ≤ ·)
  have hQ_sort : Q.Pairwise (· < ·) := by
    rw [hQ_def]
    have hs := Finset.pairwise_sort m.primeFactors (· ≤ ·)
    have hnd := Finset.sort_nodup m.primeFactors (· ≤ ·)
    exact (List.pairwise_iff_getElem.2 fun i j hi hj hij => by
      have hle := (List.pairwise_iff_getElem.1 hs) i j hi hj hij
      have hne : (m.primeFactors.sort (· ≤ ·))[i]'hi ≠ (m.primeFactors.sort (· ≤ ·))[j]'hj :=
        fun heq => absurd (hnd.getElem_inj_iff.1 heq) hij.ne
      omega)
  have hQ_mem : ∀ q, q ∈ Q ↔ q ∈ m.primeFactors := fun q => hQ_def ▸ Finset.mem_sort (· ≤ ·)

  have hQ_gt_p1 : ∀ q ∈ Q, p1 < q := by
    intro q hq
    rw [hQ_mem, Nat.mem_primeFactors] at hq
    rcases hq with ⟨hq_prime, hq_dvd, _⟩
    have hq_u : q ∣ u := dvd_trans hq_dvd ⟨p1, by rw [← hum, mul_comm]⟩
    have hp1_le : p1 ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_u
    have hne : q ≠ p1 := by
      rintro rfl
      exact hp1_ndvd_m hq_dvd
    omega

  have hQ_nmem_gt_P : ∀ q ∈ Q, q ∉ O → ∀ x ∈ P, x < q := by
    intro q hq hqO x hxP
    rw [hQ_mem, Nat.mem_primeFactors] at hq
    rcases hq with ⟨hq_prime, hq_dvd, _⟩
    have hq_u : q ∣ u := dvd_trans hq_dvd ⟨p1, by rw [← hum, mul_comm]⟩
    have hq_odd : q % 2 = 1 := by
      have h2 : ¬ 2 ∣ q := fun h => hu_ndvd (dvd_trans h hq_u)
      omega
    have hq_k : q ∣ k := dvd_trans hq_u ⟨2 ^ a, by rw [← hka, mul_comm]⟩
    by_contra hle
    have hqx : q ≤ x := Nat.le_of_not_lt hle
    have hx_mul := ((hP_mem_iff x).1 hxP).2.1
    have hq_mul : q * (q + 1) ≤ 2 * k := by
      exact le_trans (Nat.mul_le_mul hqx (Nat.add_le_add_right hqx 1)) hx_mul
    have hqP : q ∈ P := (hP_mem_iff q).2 ⟨hq_prime.one_lt.le, hq_mul, by simp [hq_odd, hq_k]⟩
    exact hqO ((hO_mem_iff q).2 ⟨hqP, hq_odd⟩)

  have hQ_at_most_one_out : ∀ i (hi : i + 1 < Q.length), Q[i]'(by omega) ∈ O := by
    intro i hi
    by_contra hnot
    set q1 := Q[i]'(by omega)
    set q2 := Q[i + 1]'(by omega)
    have hq1_lt_q2 : q1 < q2 := (List.pairwise_iff_getElem.1 hQ_sort) i (i + 1) (by omega) hi (by omega)
    have hq1_pf := (hQ_mem q1).1 (List.getElem_mem _)
    have hq2_pf := (hQ_mem q2).1 (List.getElem_mem _)
    have hq1_prime : q1.Prime := (Nat.mem_primeFactors.1 hq1_pf).1
    have hq2_prime : q2.Prime := (Nat.mem_primeFactors.1 hq2_pf).1
    have hq1_dvd : q1 ∣ m := (Nat.mem_primeFactors.1 hq1_pf).2.1
    have hq2_dvd : q2 ∣ m := (Nat.mem_primeFactors.1 hq2_pf).2.1
    have hq1_u : q1 ∣ u := dvd_trans hq1_dvd ⟨p1, by rw [← hum, mul_comm]⟩
    have hq1_odd : q1 % 2 = 1 := by
      have h2 : ¬ 2 ∣ q1 := fun h => hu_ndvd (dvd_trans h hq1_u)
      omega
    have hq1_k : q1 ∣ k := dvd_trans hq1_u ⟨2 ^ a, by rw [← hka, mul_comm]⟩
    have hq1_nP : q1 ∉ P := fun h => hnot ((hO_mem_iff q1).2 ⟨h, hq1_odd⟩)
    have hq1_mul : 2 * k < q1 * (q1 + 1) := by
      by_contra hle
      exact hq1_nP ((hP_mem_iff q1).2 ⟨hq1_prime.one_lt.le, Nat.le_of_not_lt hle, by simp [hq1_odd, hq1_k]⟩)
    have hq1_le_2q1 : q1 * (q1 + 1) ≤ 2 * (q1 ^ 2) := by
      have hle : q1 + 1 ≤ 2 * q1 := by omega
      calc q1 * (q1 + 1) ≤ q1 * (2 * q1) := Nat.mul_le_mul_left q1 hle
        _ = 2 * (q1 ^ 2) := by rw [sq]; ring
    have hk_lt_q1sq : k < q1 ^ 2 := by omega
    have hcop : Nat.Coprime q1 q2 :=
      (Nat.coprime_primes hq1_prime hq2_prime).2 hq1_lt_q2.ne
    have hprod_dvd : q1 * q2 ∣ m := hcop.mul_dvd_of_dvd_of_dvd hq1_dvd hq2_dvd
    have hprod_le : q1 * q2 ≤ m := Nat.le_of_dvd hm_pos hprod_dvd
    have hm_le_k : m ≤ k := by
      calc m ≤ p1 * m := Nat.le_mul_of_pos_left m (by omega)
        _ = u := hum
        _ ≤ 2 ^ a * u := Nat.le_mul_of_pos_left u (by positivity)
        _ = k := hka
    have hq1sq_lt_prod : q1 ^ 2 < q1 * q2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left hq1_lt_q2 hq1_prime.pos
    omega

  have hQ_idx_in_O : ∀ i (hi : i + 1 < Q.length),
      ∃ j, ∃ hj : j < O.length, i + 2 ≤ j ∧ Q[i]'(by omega) = O[j]'hj := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hmem := hQ_at_most_one_out 0 hi
      obtain ⟨j, hj, hOj⟩ := List.mem_iff_getElem.1 hmem
      have hgt : p1 < O[j]'hj := hOj ▸ hQ_gt_p1 _ (List.getElem_mem _)
      have hj2 : 2 ≤ j := by
        by_contra hlt
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · rw [hO0] at hgt; omega
        · rw [← hp1_eq_O1] at hgt; omega
      exact ⟨j, hj, hj2, hOj.symm⟩
    | succ i ihi =>
      intro hi
      obtain ⟨j0, hj0, hi2, hQ0⟩ := ihi (by omega)
      have hmem := hQ_at_most_one_out (i + 1) hi
      obtain ⟨j1, hj1, hO1⟩ := List.mem_iff_getElem.1 hmem
      have hlt_O : O[j0]'hj0 < O[j1]'hj1 := by
        rw [← hQ0, hO1]
        exact (List.pairwise_iff_getElem.1 hQ_sort) i (i + 1) (by omega) (by omega) (by omega)
      have hj0_lt_j1 : j0 < j1 := by
        by_contra hle
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hgt
        · omega
        · have := (List.pairwise_iff_getElem.1 hO_sort) j1 j0 hj1 hj0 hgt
          omega
      exact ⟨j1, hj1, by omega, hO1.symm⟩

  have hQ_bound_nonlast : ∀ i (hi : i + 1 < Q.length),
      3 * K ^ (i / 2 + 1) < Q[i]'(by omega) := by
    intro i hi
    obtain ⟨j, hj, hij, hEq⟩ := hQ_idx_in_O i hi
    rw [hEq]
    have hbase := hO_growth j (by omega) hj
    have hexp : i / 2 + 1 ≤ j / 2 := by omega
    have hpow : K ^ (i / 2 + 1) ≤ K ^ (j / 2) :=
      Nat.pow_le_pow_right hK_pos hexp
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 hpow) hbase

  have hQ_bound_last : ∀ (hs : 1 ≤ Q.length),
      3 * K ^ (max 1 (Q.length / 2)) < Q[Q.length - 1]'(by omega) := by
    intro hs
    rcases eq_or_lt_of_le hs with hs1 | hs2
    · have hmax : max 1 (Q.length / 2) = 1 := by omega
      rw [hmax, pow_one]
      set q0 := Q[Q.length - 1]'(by omega)
      by_cases hmem : q0 ∈ O
      · obtain ⟨j, hj, hOj⟩ := List.mem_iff_getElem.1 hmem
        have hgt : p1 < O[j]'hj := hOj ▸ hQ_gt_p1 q0 (List.getElem_mem _)
        have hj2 : 2 ≤ j := by
          by_contra hlt
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · rw [hO0] at hgt; omega
          · rw [← hp1_eq_O1] at hgt; omega
        rw [← hOj]
        have hbase := hO_growth j hj2 hj
        have hpow : K ≤ K ^ (j / 2) := by
          simpa using Nat.pow_le_pow_right hK_pos (by omega : 1 ≤ j / 2)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 hpow) hbase
      · have hE1_mem : E[1]'(by omega) ∈ P := ((hE_mem_iff _).1 (List.getElem_mem _)).1
        have hE1_eq : E[1]'(by omega) = K * p1 := by
          rw [hE_get_mul 1 (by omega), ← hp1_eq_O1]
        have hgt := hQ_nmem_gt_P q0 (List.getElem_mem _) hmem _ hE1_mem
        rw [hE1_eq] at hgt
        have hle : 3 * K ≤ K * p1 := by
          calc 3 * K = K * 3 := by ring
            _ ≤ K * p1 := Nat.mul_le_mul_left K hp1_ge3
        exact lt_of_le_of_lt hle hgt
    · have hmax : max 1 (Q.length / 2) = Q.length / 2 := by omega
      rw [hmax]
      obtain ⟨j, hj, hij, hEq⟩ := hQ_idx_in_O (Q.length - 2) (by omega)
      have hj_ge : Q.length ≤ j := by omega
      have hlt_q : O[j]'hj < Q[Q.length - 1]'(by omega) := by
        rw [← hEq]
        exact (List.pairwise_iff_getElem.1 hQ_sort) (Q.length - 2) (Q.length - 1)
          (by omega) (by omega) (by omega)
      have hbase := hO_growth j (by omega) hj
      have hexp : Q.length / 2 ≤ j / 2 := Nat.div_le_div_right hj_ge
      have hpow : K ^ (Q.length / 2) ≤ K ^ (j / 2) := Nat.pow_le_pow_right hK_pos hexp
      exact lt_trans (lt_of_le_of_lt (Nat.mul_le_mul_left 3 hpow) hbase) hlt_q

  -- Part 2: 3 * (∑ d ∈ k.divisors, d) < 8 * k
  have h_upper : 3 * (∑ d ∈ k.divisors, d) < 8 * k := by
    have hsigma_k : ∑ d ∈ k.divisors, d =
        (∑ d ∈ (2 ^ a).divisors, d) * (∑ d ∈ p1.divisors, d) * (∑ d ∈ m.divisors, d) := by
      have h1 : ∑ d ∈ k.divisors, d =
          (∑ d ∈ (2 ^ a).divisors, d) * (∑ d ∈ u.divisors, d) := by
        rw [← hka]
        simpa [ArithmeticFunction.sigma_apply] using
          (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_2a_u
      have h2 : ∑ d ∈ u.divisors, d =
          (∑ d ∈ p1.divisors, d) * (∑ d ∈ m.divisors, d) := by
        rw [← hum]
        simpa [ArithmeticFunction.sigma_apply] using
          (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_p1_m
      rw [h1, h2, mul_assoc]
    have hsigma_p1 : ∑ d ∈ p1.divisors, d = p1 + 1 := by
      rw [Nat.Prime.divisors hp1_prime]
      simp [Finset.sum_pair hp1_prime.ne_one.symm, add_comm]
    have hk_pos_q : (0 : ℚ) < k := by exact_mod_cast hk
    have hK_q : (4 : ℚ) ≤ K := by exact_mod_cast hK_ge4
    have hm_div_le : (∑ d ∈ m.divisors, (d : ℚ)) / m ≤
        (Q.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1))).prod := by
      have h1 := sigma_div_le_prod_primeFactors m hm_pos
      have hprod_eq : ∏ q ∈ m.primeFactors, (q : ℚ) / (q - 1) =
          (Q.map (fun q : ℕ => (q : ℚ) / (q - 1))).prod := by
        have h_toFinset : Q.toFinset = m.primeFactors := by
          ext q; simp [hQ_mem]
        rw [← h_toFinset, List.prod_toFinset _ hQ_nodup]
      have hmap_eq : Q.map (fun q : ℕ => (q : ℚ) / (q - 1)) =
          Q.map (fun q : ℕ => (1 : ℚ) + 1 / ((q : ℚ) - 1)) := by
        apply List.map_congr_left
        intro q hq
        have hq2 : (2 : ℚ) ≤ q := by
          have := (Nat.mem_primeFactors.1 ((hQ_mem q).1 hq)).1.two_le
          exact_mod_cast this
        have : (q : ℚ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [hprod_eq, hmap_eq] at h1
      exact h1
    have hkey := prod_one_add_bound K hK_ge4 Q hQ_bound_nonlast hQ_bound_last
    have h_ratio : (∑ d ∈ k.divisors, (d : ℚ)) / k < 8 / 3 := by
      have hp1_le : (1 : ℚ) + 1 / (p1 : ℚ) ≤ 4 / 3 := by
        have hp1_q : (3 : ℚ) ≤ p1 := by exact_mod_cast hp1_ge3
        have : 1 / (p1 : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp1_q
        linarith
      have h2_eq : (2 * k : ℚ) = (K : ℚ) * (p1 : ℚ) * (m : ℚ) := by
        have : 2 * k = K * p1 * m := by rw [h2k_eq, ← hum]; ring
        exact_mod_cast this
      have hk_eq_q : (k : ℚ) = ((K : ℚ) / 2) * (p1 : ℚ) * (m : ℚ) := by linarith
      have hsig_q : (∑ d ∈ k.divisors, (d : ℚ)) =
          ((K : ℚ) - 1) * ((p1 : ℚ) + 1) * (∑ d ∈ m.divisors, (d : ℚ)) := by
        have h1 : ∑ d ∈ k.divisors, d = (K - 1) * (p1 + 1) * ∑ d ∈ m.divisors, d := by
          rw [hsigma_k, hsigma_2a, hsigma_p1]
        have hK1 : (1 : ℕ) ≤ K := by omega
        have hcast := congrArg (Nat.cast (R := ℚ)) h1
        push_cast [hK1] at hcast
        exact hcast
      have hp1_pos : (0 : ℚ) < p1 := by positivity
      have hm_pos_q : (0 : ℚ) < m := by positivity
      have hK_pos_q : (0 : ℚ) < K := by positivity
      have hdiv_eq : (∑ d ∈ k.divisors, (d : ℚ)) / k =
          2 * (1 - 1 / (K : ℚ)) * (1 + 1 / (p1 : ℚ)) * ((∑ d ∈ m.divisors, (d : ℚ)) / m) := by
        rw [hsig_q, hk_eq_q]
        field_simp
      have h_prod_lt : (1 - 1 / (K : ℚ)) * ((∑ d ∈ m.divisors, (d : ℚ)) / m) < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm_div_le (by
          have : 1 / (K : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hK_q
          linarith)) hkey
      rw [hdiv_eq]
      calc 2 * (1 - 1 / (K : ℚ)) * (1 + 1 / (p1 : ℚ)) * ((∑ d ∈ m.divisors, (d : ℚ)) / m)
          = 2 * (1 + 1 / (p1 : ℚ)) * ((1 - 1 / (K : ℚ)) * ((∑ d ∈ m.divisors, (d : ℚ)) / m)) := by ring
        _ ≤ (8 / 3 : ℚ) * ((1 - 1 / (K : ℚ)) * ((∑ d ∈ m.divisors, (d : ℚ)) / m)) := by
            apply mul_le_mul_of_nonneg_right (by linarith)
            apply mul_nonneg _ (by positivity)
            have : 1 / (K : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hK_q
            linarith
        _ < (8 / 3 : ℚ) * 1 := by
            apply mul_lt_mul_of_pos_left h_prod_lt (by norm_num)
        _ = 8 / 3 := mul_one _
    have hq_lt : 3 * (∑ d ∈ k.divisors, (d : ℚ)) < 8 * (k : ℚ) := by
      rw [div_lt_div_iff₀ hk_pos_q (by norm_num)] at h_ratio
      linarith
    have hq_lt' : ((3 * ∑ d ∈ k.divisors, d : ℕ) : ℚ) < ((8 * k : ℕ) : ℚ) := by
      push_cast
      exact hq_lt
    exact Nat.cast_lt.mp hq_lt'

  exact ⟨h_lower, h_upper⟩

end OMA.A392096Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a392096.main :=
  OMA.A392096Proof.main_proof
