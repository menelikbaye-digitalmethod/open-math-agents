import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1

-- Credit: @intellicoins1

/-!
The parent-chain estimate and finite rectangle follow @npnelson (#59078),
@manolosake (#54006), @MacChan1203 (#53501, #222744, #224098) and
@adammcarter. The three recalculated rational profiles test missing 61,
missing 73, and absence of a supplier of 13 under the unique supplier of 7.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem root_index_form {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (leaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∃ k j : ℕ, 1 ≤ k ∧ Odd (k+j) ∧ q+1 = 2^k*5^j := by
  obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1 ≠ 0) leaf
  refine ⟨k, j, ?_, ?_, he⟩
  · by_contra h
    have hk : k = 0 := by omega
    have ho := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hf := Nat.odd_iff.mp ((by decide : Odd (5 : ℕ)).pow (n := j))
    simp only [hk, pow_zero, one_mul] at he
    omega
  · by_contra h
    have heven : Even (k+j) := Nat.not_odd_iff_even.mp h
    obtain ⟨m, hm⟩ := heven
    have modEq : q+1 ≡ 1 [MOD 3] := calc
      q+1 = 2^k*5^j := he
      _ ≡ 2^k*2^j [MOD 3] := (Nat.ModEq.refl _).mul ((by decide : 5 ≡ 2 [MOD 3]).pow j)
      _ = 2^(k+j) := (pow_add _ _ _).symm
      _ = (2^2)^m := by rw [hm, ← pow_mul]; congr 1; omega
      _ ≡ 1^m [MOD 3] := (by decide : 2^2 ≡ 1 [MOD 3]).pow m
      _ = 1 := one_pow m
    have d : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by change (q+1)%3=1%3 at modEq; omega)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp d).symm

private theorem parent_form {q r : ℕ} (pq : q.Prime) (hq : q ≠ 2) (pr : r.Prime)
    (hr : r ≠ 2) (hd : r ∣ 1+q) : ∃ t : ℕ, 0 < t ∧ 1+q = 2*t*r := by
  obtain ⟨u,hu⟩ := pq.odd_of_ne_two hq
  have he : 2 ∣ 1+q := ⟨u+1, by omega⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk] at he
  have hnr : ¬ 2 ∣ r := fun h => hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h).symm
  obtain ⟨t,ht⟩ := (Nat.prime_two.dvd_mul.mp he).resolve_left hnr
  refine ⟨t, ?_, by rw [hk, ht]; ring⟩
  by_contra! ht0
  simp [show t=0 by omega] at ht
  simp [ht] at hk

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem bound_with_profile (mode : Fin 3) {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (e_min : 41 ≤ n.factorization 5) (gateP : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 5 → (if mode = 0 then decide (p ≠ 61) else if mode = 1 then decide (p ≠ 73) else decide (¬13 ∣ p+1 ∧ (7 ∣ p+1 → p = 13))) = true)
    (large : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q+1 → 5000 ≤ q) :
    padicValNat 2 n ≤ 19 := by
  -- The default potential bounds the weight of any odd support prime.
  let potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

  let abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

  let terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

  have potential_ge_one (p : ℕ) : 1 ≤ potential p := by
    unfold potential
    split
    · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
    · rfl

  have charge_eq {q : ℕ} (h : 2 < q) :
      abundance q * potential q = terminalFactor q := by
    have hq : (2:ℚ) < q := by exact_mod_cast h
    simp only [abundance, potential, if_pos h, terminalFactor]
    field_simp

  -- The first K possible parents are tested individually. The remaining parents share a geometric bound.
  let maxList (b : ℚ) (xs : List ℚ) : ℚ := xs.foldr max b

  have maxList_base (b : ℚ) (xs : List ℚ) : b ≤ maxList b xs := by
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih => exact ih.trans (le_max_right ..)

  have le_maxList_of_mem {x b : ℚ} {xs : List ℚ} (h : x ∈ xs) :
      x ≤ maxList b xs := by
    induction xs with
    | nil => simp at h
    | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hy
      · exact le_max_left ..
      · exact (ih hy).trans (le_max_right ..)

  let primeParent (r i : ℕ) : ℕ := 2*(i+1)*r-1

  let parentTail (K r : ℕ) : ℚ :=
    let n := (2*((K:ℚ)+1)*r)
    n/(n-2)

  let windowValue (permitted : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ) (r : ℕ) : ℚ :=
    maxList (parentTail K r) ((List.range K).map fun i =>
      let q := primeParent r i
      if permitted q then abundance q * w q else 1)

  have charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
      (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
    have hq' : (2:ℚ)<q := by exact_mod_cast hq
    have hr' : (2:ℚ)<r := by exact_mod_cast hr
    have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
    simp only [abundance, potential, if_pos hq, if_pos hr]
    have hz : (q:ℚ)≠0 := by linarith
    field_simp
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

  have tail_dominates {q r K : ℕ} (hq : 2<q) (hr : 2<r)
      (h : 2*(K+1)*r ≤ 1+q) : abundance q*potential q ≤ parentTail K r := by
    have hq' : (2:ℚ)<q := by exact_mod_cast hq
    have hr' : (2:ℚ)<r := by exact_mod_cast hr
    have he : 2*((K:ℚ)+1)*r ≤ 1+q := by exact_mod_cast h
    have hk : 0 ≤ (K:ℚ)*r := by positivity
    have hz : (q:ℚ)≠0 := by linarith
    have id : abundance q*potential q = ((q:ℚ)+1)/((q:ℚ)-1) := by
      simp only [abundance, potential, if_pos hq]
      field_simp
    simp only [id, parentTail]
    apply (div_le_div_iff₀ (by linarith) (by nlinarith)).mpr
    nlinarith

  have parent_window_bound (P : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ)
      (hle : ∀ n, w n ≤ potential n) {q r : ℕ}
      (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
      (hd : r ∣ 1+q) (hp : P q = true) : abundance q*w q ≤ windowValue P K w r := by
    have q2 : 2 < q := by have h := pq.two_le; omega
    have r2 : 2 < r := by have h := pr.two_le; omega
    obtain ⟨t,ht,he⟩ := parent_form pq oq pr orr hd
    by_cases h : t ≤ K
    · have hi : t-1 < K := by omega
      have he' : primeParent r (t-1) = q := by
        simp only [primeParent, show t-1+1=t by omega]
        omega
      apply le_maxList_of_mem
      apply List.mem_map.mpr
      refine ⟨t-1, List.mem_range.mpr hi, ?_⟩
      simp only [he', hp, if_true]
    · apply (mul_le_mul_of_nonneg_left (hle q) (by unfold abundance; positivity)).trans
      apply (tail_dominates q2 r2 (K := K) ?_).trans (maxList_base ..)
      rw [he]
      exact Nat.mul_le_mul_right r (by omega)

  -- An entry stores the prime, the search width, and the improved upper bound.
  let profileWeight (rows : List (ℕ × ℕ × ℚ)) (p : ℕ) : ℚ :=
    match rows.find? (fun e => e.1 == p) with
    | some e => e.2.2
    | none => potential p

  let permittedParent (c : ℕ) (D : Finset ℕ) (q : ℕ) : Bool :=
    decide (¬q ∣ c ∧ q ∉ D) &&
      (List.range 31).all (fun i => decide (q ≤ i+2 ∨ ¬(i+2) ∣ q))

  have permittedParent_of_prime {q c : ℕ} {D : Finset ℕ} (hp : q.Prime)
      (hc : ¬q ∣ c) (hD : q ∉ D) : permittedParent c D q = true := by
    simp only [permittedParent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hc, hD⟩, ?_⟩
    intro i _
    by_cases hi : q ≤ i+2
    · exact Or.inl hi
    · refine Or.inr fun hd => ?_
      rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega

  have child_size {q r : ℕ} (pq : q.Prime) (oq : q ≠ 2)
      (pr : r.Prime) (orr : r ≠ 2) (h : r ∣ 1+q) : 2*r ≤ 1+q := by
    simpa only [Nat.add_comm 1 q] using
      two_mul_le pr orr pq oq (by simpa only [Nat.add_comm 1 q] using h)

  let fiveProfileOK (P : ℕ → Bool) (rows : List (ℕ × ℕ × ℚ)) : Bool :=
    rows.all fun e => decide (1 ≤ e.2.2 ∧ e.2.2 ≤ potential e.1 ∧
      windowValue P e.2.1 (profileWeight rows) e.1 ≤ e.2.2)

  have fiveProfile_bounds {P : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (h : fiveProfileOK P rows = true) (p : ℕ) :
      1 ≤ profileWeight rows p ∧ profileWeight rows p ≤ potential p := by
    unfold profileWeight
    cases he : rows.find? (fun e => e.1 == p) with
    | none => exact ⟨potential_ge_one _,le_rfl⟩
    | some e =>
      have eq : e.1 = p := by
        simpa using List.find?_some (p := fun e : ℕ × ℕ × ℚ => e.1 == p) he
      have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
      simp only [decide_eq_true_eq] at hv
      exact ⟨hv.1,eq ▸ hv.2.1⟩

  have fiveProfile_child {P : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (h : fiveProfileOK P rows = true) {q r : ℕ}
      (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
      (div : r ∣ 1+q) (permitted : P q = true) :
      abundance q*profileWeight rows q ≤ profileWeight rows r := by
    have lepot (x : ℕ) := (fiveProfile_bounds h x).2
    cases he : rows.find? (fun e => e.1 == r) with
    | none =>
      have key : profileWeight rows r = potential r := by simp only [profileWeight,he]
      rw [key]
      apply (mul_le_mul_of_nonneg_left (lepot q) (by unfold abundance; positivity)).trans
      apply charge_le_at_floor (by have := pq.two_le; omega) (by have := pr.two_le; omega)
      exact child_size pq oq pr orr div
    | some e =>
      have eq : e.1 = r := by
        simpa using List.find?_some (p := fun e : ℕ × ℕ × ℚ => e.1 == r) he
      have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
      simp only [decide_eq_true_eq] at hv
      have hb := parent_window_bound P e.2.1 (profileWeight rows) lepot pq oq pr orr div permitted
      have key : profileWeight rows r = e.2.2 := by simp only [profileWeight,he]
      rw [key]
      exact hb.trans (eq ▸ hv.2.2)

  let fiveLargeSourcePermitted (p : ℕ) : Bool :=
    decide (p=3 ∨ p%3=1 ∨ 5000≤p) && permittedParent 1 ∅ p &&
      decide (p≤41 ∨ ¬41 ∣ p) && decide (p≤43 ∨ ¬43 ∣ p) && (if mode = 0 then decide (p ≠ 61) else if mode = 1 then decide (p ≠ 73) else decide (¬13 ∣ p+1 ∧ (7 ∣ p+1 → p = 13)))

  -- Each row is checked against all permitted small parents and its infinite tail.
  let fiveLargeSourceRows : List (ℕ × ℕ × ℚ) :=
  [
    ⟨3, 833, (5001/4999 : ℚ)⟩,
    ⟨7, 142, if mode = 0 then (256/235 : ℚ) else if mode = 1 then (256/235 : ℚ) else (539/500 : ℚ)⟩,
    ⟨13, 76, if mode = 0 then (1664/1645 : ℚ) else if mode = 1 then (1664/1645 : ℚ) else (1001/1000 : ℚ)⟩,
    ⟨19, 52, if mode = 0 then (266/255 : ℚ) else if mode = 1 then (1520/1477 : ℚ) else (760/729 : ℚ)⟩,
    ⟨31, 32, if mode = 0 then (310/309 : ℚ) else (372/365 : ℚ)⟩,
    ⟨37, 27, if mode = 0 then (259/255 : ℚ) else if mode = 1 then (1480/1477 : ℚ) else (740/729 : ℚ)⟩,
    ⟨43, 23, if mode = 0 then (301/300 : ℚ) else if mode = 1 then (301/300 : ℚ) else (1720/1717 : ℚ)⟩,
    ⟨61, 16, (366/365 : ℚ)⟩,
    ⟨67, 14, if mode = 0 then (469/468 : ℚ) else if mode = 1 then (469/468 : ℚ) else (1005/1004 : ℚ)⟩,
    ⟨73, 13, if mode = 0 then (511/510 : ℚ) else if mode = 1 then (511/510 : ℚ) else (730/729 : ℚ)⟩,
    ⟨79, 12, (1264/1251 : ℚ)⟩,
    ⟨97, 10, (776/771 : ℚ)⟩,
    ⟨103, 9, (1648/1645 : ℚ)⟩,
    ⟨109, 9, (1090/1089 : ℚ)⟩,
    ⟨127, 7, if mode = 0 then (889/888 : ℚ) else if mode = 1 then (889/888 : ℚ) else (1016/1015 : ℚ)⟩,
    ⟨139, 7, (1112/1107 : ℚ)⟩,
    ⟨151, 6, (1057/1056 : ℚ)⟩,
    ⟨157, 6, (1256/1251 : ℚ)⟩,
    ⟨163, 6, (652/651 : ℚ)⟩,
    ⟨181, 5, (724/723 : ℚ)⟩,
    ⟨193, 5, (772/771 : ℚ)⟩,
    ⟨199, 5, (597/595 : ℚ)⟩,
    ⟨211, 4, (633/631 : ℚ)⟩,
    ⟨223, 4, (892/891 : ℚ)⟩,
    ⟨229, 4, (687/685 : ℚ)⟩,
    ⟨241, 4, (1205/1204 : ℚ)⟩,
    ⟨271, 3, (1084/1081 : ℚ)⟩,
    ⟨277, 3, (1108/1107 : ℚ)⟩,
    ⟨283, 3, (1132/1131 : ℚ)⟩,
    ⟨307, 3, (1228/1225 : ℚ)⟩,
    ⟨313, 3, (1252/1251 : ℚ)⟩,
    ⟨337, 2, (1348/1345 : ℚ)⟩,
    ⟨349, 2, (1047/1046 : ℚ)⟩,
    ⟨367, 2, (1468/1465 : ℚ)⟩,
    ⟨373, 2, (1119/1118 : ℚ)⟩,
    ⟨379, 2, (1516/1513 : ℚ)⟩,
    ⟨397, 2, (1191/1190 : ℚ)⟩,
    ⟨409, 2, (1227/1226 : ℚ)⟩,
    ⟨421, 2, (1263/1262 : ℚ)⟩,
    ⟨433, 2, (1299/1298 : ℚ)⟩,
    ⟨457, 2, (1371/1370 : ℚ)⟩,
    ⟨463, 2, (1389/1388 : ℚ)⟩,
    ⟨487, 2, (1461/1460 : ℚ)⟩,
    ⟨523, 1, (1046/1045 : ℚ)⟩,
    ⟨541, 1, (1082/1081 : ℚ)⟩,
    ⟨571, 1, (1142/1141 : ℚ)⟩,
    ⟨613, 1, (1226/1225 : ℚ)⟩,
    ⟨631, 1, (1262/1261 : ℚ)⟩,
    ⟨643, 1, (1286/1285 : ℚ)⟩,
    ⟨673, 1, (1346/1345 : ℚ)⟩,
    ⟨709, 1, (1418/1417 : ℚ)⟩,
    ⟨733, 1, (1466/1465 : ℚ)⟩,
    ⟨739, 1, (1478/1477 : ℚ)⟩,
    ⟨751, 1, (1502/1501 : ℚ)⟩,
    ⟨757, 1, (1514/1513 : ℚ)⟩,
    ⟨769, 1, (1538/1537 : ℚ)⟩,
    ⟨787, 1, (1574/1573 : ℚ)⟩,
    ⟨823, 1, (1646/1645 : ℚ)⟩,
    ⟨853, 1, (1706/1705 : ℚ)⟩,
    ⟨859, 1, (1718/1717 : ℚ)⟩,
    ⟨883, 1, (1766/1765 : ℚ)⟩,
    ⟨907, 1, (1814/1813 : ℚ)⟩,
    ⟨919, 1, (1838/1837 : ℚ)⟩,
    ⟨991, 1, (1982/1981 : ℚ)⟩
  ]

  have five_large_source_profile_checked :
      fiveProfileOK fiveLargeSourcePermitted fiveLargeSourceRows = true := by
    fin_cases mode <;> decide +kernel

  -- The finite rectangle uses exact weights at small primes and the default bound at large indices.
  let fiveRootFactor (i j : ℕ) : ℚ :=
    let p := 2^i*5^j-1
    if Odd (i+j) then
      if p≤2000 then
        if p.Prime then abundance p*profileWeight fiveLargeSourceRows p else 1
      else terminalFactor p
    else 1

  let fiveRootRectangle : ℚ :=
    ∏ i ∈ Finset.Icc 1 14, ∏ j ∈ Finset.range 7, fiveRootFactor i j

  let fiveRootTailLoss : ℚ := 4*(5/(4*(2:ℚ)^14)+1/(4*(5:ℚ)^6))

  have five_large_source_numeric_gap :
      (4/3 : ℚ)*(5001/4999)*(1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
        fiveRootRectangle/(1-fiveRootTailLoss) < 2 := by
    fin_cases mode <;> decide +kernel

  have five_large_source_permitted_of_prime {p : ℕ} (prime : p.Prime) (pass : (if mode = 0 then decide (p ≠ 61) else if mode = 1 then decide (p ≠ 73) else decide (¬13 ∣ p+1 ∧ (7 ∣ p+1 → p = 13))) = true)
      (cases : p=3 ∨ p%3=1 ∨ 5000≤p) : fiveLargeSourcePermitted p = true := by
    simp only [fiveLargeSourcePermitted,Bool.and_eq_true,decide_eq_true_eq]
    have gate (d : ℕ) (hd : 2≤d) : p≤d ∨ ¬d ∣ p := by
      by_cases le : p≤d
      · exact Or.inl le
      · refine Or.inr fun div => ?_
        rcases (Nat.dvd_prime prime).mp div with one | eq <;> omega
    exact ⟨⟨⟨⟨cases,permittedParent_of_prime prime prime.not_dvd_one (by simp)⟩,
      gate 41 (by decide)⟩,gate 43 (by decide)⟩,pass⟩

  have abundance_eq_one_add_inv {p : ℕ} (pos : 0<p) :
      abundance p = 1+1/(p:ℚ) := by
    unfold abundance
    rw [add_div,div_self (by exact_mod_cast pos.ne')]

  -- The master chain estimate turns the balance equation into a lower bound on the root product.
  have five_kernel_profile_leaf_bound {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*5^e*(∏ p ∈ P, p))
      (permitted : ∀ p ∈ P, fiveLargeSourcePermitted p = true) :
      ∃ L : Finset ℕ, L ⊆ P ∧
        (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
        (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
          ∏ q ∈ L, abundance q*profileWeight fiveLargeSourceRows q := by
    let β (p : ℕ) := abundance p*profileWeight fiveLargeSourceRows p
    have hB (p : ℕ) (hp : p ∈ P) :
        1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
      have bounds := fiveProfile_bounds five_large_source_profile_checked p
      have p2 : 2<p := by have := (prime p hp).1.two_le; have := (prime p hp).2; omega
      have apos : 0≤abundance p := by unfold abundance; positivity
      constructor
      · rw [← abundance_eq_one_add_inv (prime p hp).1.pos]
        exact le_mul_of_one_le_right apos bounds.1
      · change abundance p*profileWeight fiveLargeSourceRows p ≤ terminalFactor p
        rw [← charge_eq p2]
        exact mul_le_mul_of_nonneg_left bounds.2 apos
    have h4 (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (div : r ∣ p+1) :
        (1+1/(r:ℚ))*β p ≤ β r := by
      have step := fiveProfile_child five_large_source_profile_checked (prime p hp).1 (prime p hp).2
        (prime r hr).1 (prime r hr).2 (by simpa [Nat.add_comm] using div)
        (permitted p hp)
      have nonneg : 0≤abundance r := by unfold abundance; positivity
      have scaled := mul_le_mul_of_nonneg_left step nonneg
      simpa only [β,abundance_eq_one_add_inv (prime r hr).1.pos] using scaled
    obtain ⟨L,sub,leaves,bound⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen prime
        (fun c cp div => Finset.mem_singleton.mpr
          ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_five).mp (cp.dvd_of_dvd_pow div))) (by positivity) balance β hB
        (fun p hp r hr div _ _ => h4 p hp r hr div)
    refine ⟨L,sub,?_,?_⟩
    · intro q hq c cp odd div
      exact Finset.mem_singleton.mp (leaves q hq c cp odd div)
    · simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,β] using bound

  let rootWeight (q : ℕ) : ℚ := abundance q * profileWeight fiveLargeSourceRows q

  have rootWeight_nonneg (q : ℕ) : 0 ≤ rootWeight q :=
    mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (fiveProfile_bounds five_large_source_profile_checked q).1)

  have rootWeight_one {q : ℕ} (hq : 0 < q) : 1 ≤ rootWeight q := by
    have pos : (0 : ℚ) < q := by exact_mod_cast hq
    apply one_le_mul_of_one_le_of_one_le _ (fiveProfile_bounds five_large_source_profile_checked q).1
    unfold abundance
    exact (one_le_div pos).mpr (by linarith)

  have rootWeight_le {q : ℕ} (hq : 2 < q) : rootWeight q ≤ terminalFactor q := by
    rw [← charge_eq hq]
    exact mul_le_mul_of_nonneg_left (fiveProfile_bounds five_large_source_profile_checked q).2
      (by unfold abundance; positivity)

  have rootFactor_one (k j : ℕ) : 1 ≤ fiveRootFactor k j := by
    unfold fiveRootFactor
    dsimp only
    split_ifs with ho hcut hp
    · exact rootWeight_one hp.pos
    · rfl
    · unfold terminalFactor
      have h : (1 : ℚ) < ↑(2^k*5^j-1 : ℕ) := by exact_mod_cast (by omega : 1 < 2^k*5^j-1)
      exact (one_le_div (by linarith)).mpr (by linarith)
    · rfl

  have rootWeight_le_factor {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) : rootWeight q ≤ fiveRootFactor k j := by
    have ep : 2^k*5^j-1=q := by omega
    simp only [fiveRootFactor, ep, if_pos ho, if_pos hq]
    split
    · exact le_rfl
    · exact rootWeight_le (lt_of_le_of_ne hq.two_le hq2.symm)

  -- Distinct roots occupy distinct cells because their indices recover q + 1.
  have rectangle_root_product (S : Finset ℕ) (K J : ℕ → ℕ)
      (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
      (index : ∀ q ∈ S, 1 ≤ K q ∧ K q ≤ 14 ∧ J q < 7 ∧
        Odd (K q + J q) ∧ q+1=2^(K q)*5^(J q)) :
      ∏ q ∈ S, rootWeight q ≤ fiveRootRectangle := by
    classical
    let key (q : ℕ) := (K q, J q)
    let F (x : ℕ × ℕ) := fiveRootFactor x.1 x.2
    have inj : ∀ q ∈ S, ∀ r ∈ S, key q = key r → q=r := by
      intro q hq r hr eq
      have hk : K q = K r := congrArg Prod.fst eq
      have hj : J q = J r := congrArg Prod.snd eq
      have e := (index q hq).2.2.2.2
      rw [hk, hj, ← (index r hr).2.2.2.2] at e
      omega
    have sub : S.image key ⊆ (Finset.Icc 1 14) ×ˢ (Finset.range 7) := by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(index q hq).1, (index q hq).2.1⟩,
        Finset.mem_range.mpr (index q hq).2.2.1⟩
    calc
      _ ≤ ∏ q ∈ S, F (key q) := Finset.prod_le_prod (fun q _ => rootWeight_nonneg q)
        (fun q hq => rootWeight_le_factor (hp q hq).1 (hp q hq).2
          (index q hq).2.2.2.1 (index q hq).2.2.2.2)
      _ = ∏ x ∈ S.image key, F x := (Finset.prod_image inj).symm
      _ ≤ ∏ x ∈ (Finset.Icc 1 14) ×ˢ (Finset.range 7), F x :=
        Finset.prod_le_prod_of_subset_of_one_le sub
          (fun x _ => zero_le_one.trans (rootFactor_one x.1 x.2)) (fun x _ _ => rootFactor_one x.1 x.2)
      _ = _ := Finset.prod_product _ _ F

  let fiberCap (j : ℕ) : ℚ :=
    let u : ℕ := 2^14*5^j
    (u : ℚ)/((u : ℚ)-2)

  -- Beyond the first-index cutoff, bound each of the seven second-index fibers separately.
  have large_first_index_product (S : Finset ℕ) (K J : ℕ → ℕ)
      (hp : ∀ q ∈ S, 2 < q)
      (index : ∀ q ∈ S, 14 < K q ∧ J q < 7 ∧ q+1=2^(K q)*5^(J q)) :
      ∏ q ∈ S, rootWeight q ≤ ∏ j ∈ Finset.range 7, fiberCap j := by
    classical
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range 7) (g := J)
      (fun q hq => Finset.mem_range.mpr (index q hq).2.1) rootWeight]
    refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q _ => rootWeight_nonneg q) ?_
    intro j _
    let T := S.filter fun q => J q = j
    have sub : T ⊆ S := Finset.filter_subset _ _
    calc
      _ ≤ ∏ q ∈ T, terminalFactor q := Finset.prod_le_prod (fun q _ => rootWeight_nonneg q)
        (fun q hq => rootWeight_le (hp q (sub hq)))
      _ ≤ fiberCap j := by
        have hpow : 1 ≤ (5 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
        apply fiber_bound (u := 2^14*5^j) (by omega)
        intro q hq
        have eq := (Finset.mem_filter.mp hq).2
        obtain ⟨hk, _, he⟩ := index q (sub hq)
        refine ⟨K q - 14, by omega, ?_⟩
        calc
          q+1 = 2^(K q)*5^j := eq ▸ he
          _ = 2^(K q-14)*(2^14*5^j) := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            omega

  -- The rectangle and its two disjoint tails cover all roots other than three.
  have product_non_three (S : Finset ℕ)
      (prime : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
      (ne_three : ∀ q ∈ S, q ≠ 3)
      (leaf : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
      ∏ q ∈ S, rootWeight q ≤ fiveRootRectangle/(1-fiveRootTailLoss) := by
    classical
    choose! K J form using (fun q hq =>
      root_index_form (prime q hq).1 (prime q hq).2 (ne_three q hq) (leaf q hq))
    let C := S.filter fun q => J q < 7
    let Z := S.filter fun q => ¬ J q < 7
    let D := C.filter fun q => K q ≤ 14
    let T := C.filter fun q => ¬ K q ≤ 14
    have csub : C ⊆ S := Finset.filter_subset _ _
    have zsub : Z ⊆ S := Finset.filter_subset _ _
    have dsub : D ⊆ C := Finset.filter_subset _ _
    have tsub : T ⊆ C := Finset.filter_subset _ _
    have gt (q) (hq : q ∈ S) : 2 < q := by have := (prime q hq).1.two_le; have := (prime q hq).2; omega
    have rect := rectangle_root_product D K J (fun q hq => prime q (csub (dsub hq))) (by
      intro q hq
      obtain ⟨hk, ho, he⟩ := form q (csub (dsub hq))
      exact ⟨hk, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (dsub hq)).2, ho, he⟩)
    have tailK := large_first_index_product T K J (fun q hq => gt q (csub (tsub hq))) (by
      intro q hq
      exact ⟨lt_of_not_ge (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (tsub hq)).2,
        (form q (csub (tsub hq))).2.2⟩)
    have tailJ : ∏ q ∈ Z, rootWeight q ≤ (5:ℚ)^7/((5:ℚ)^7-3) := by
      refine (Finset.prod_le_prod (g := terminalFactor) (fun q _ => rootWeight_nonneg q)
        (fun q hq => rootWeight_le (gt q (zsub hq)))).trans ?_
      apply zleaf_bound (z := 5) (by decide) 7 (by decide)
      intro q hq
      obtain ⟨hk, _, he⟩ := form q (zsub hq)
      exact ⟨K q, J q, hk, le_of_not_gt (Finset.mem_filter.mp hq).2, he⟩
    have nn (U : Finset ℕ) : 0 ≤ ∏ q ∈ U, rootWeight q := Finset.prod_nonneg fun q _ => rootWeight_nonneg q
    have rect_nn := (nn D).trans rect
    have cap_nn := (nn T).trans tailK
    have caps : (∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3)) ≤
        1/(1-fiveRootTailLoss) := by decide +kernel
    calc
      _ = (∏ q ∈ C, rootWeight q)*(∏ q ∈ Z, rootWeight q) :=
        (Finset.prod_filter_mul_prod_filter_not S (fun q => J q < 7) rootWeight).symm
      _ = ((∏ q ∈ D, rootWeight q)*(∏ q ∈ T, rootWeight q))*(∏ q ∈ Z, rootWeight q) := by
        rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q ≤ 14) rootWeight]
      _ ≤ (fiveRootRectangle*(∏ j ∈ Finset.range 7, fiberCap j))*((5:ℚ)^7/((5:ℚ)^7-3)) :=
        mul_le_mul (mul_le_mul rect tailK (nn T) rect_nn) tailJ (nn Z) (mul_nonneg rect_nn cap_nn)
      _ = fiveRootRectangle*((∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3))) := mul_assoc _ _ _
      _ ≤ fiveRootRectangle*(1/(1-fiveRootTailLoss)) := mul_le_mul_of_nonneg_left caps rect_nn
      _ = _ := by ring

  have five_kernel_root_product_bound (L : Finset ℕ)
      (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
      (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
      (∏ q ∈ L, abundance q*profileWeight fiveLargeSourceRows q) ≤
        (4/3 : ℚ)*(5001/4999)*fiveRootRectangle/(1-fiveRootTailLoss) := by
    classical
    let S := L.filter fun q => ¬q=3
    have sub : S ⊆ L := Finset.filter_subset _ _
    have rest := product_non_three S (fun q hq => prime q (sub hq))
      (fun _ hq => (Finset.mem_filter.mp hq).2) (fun q hq => leaf q (sub hq))
    have three : ∏ q ∈ L.filter (fun q => q=3), rootWeight q ≤ (4/3:ℚ)*(5001/4999) := by
      rw [Finset.filter_eq']
      split_ifs
      · rw [Finset.prod_singleton]
        fin_cases mode <;> decide +kernel
      · rw [Finset.prod_empty]
        norm_num
    calc
      _ = (∏ q ∈ L.filter (fun q => q=3), rootWeight q)*(∏ q ∈ S, rootWeight q) :=
        (Finset.prod_filter_mul_prod_filter_not L (fun q => q=3) rootWeight).symm
      _ ≤ (4/3:ℚ)*(5001/4999)*(fiveRootRectangle/(1-fiveRootTailLoss)) :=
        mul_le_mul three rest (Finset.prod_nonneg fun q _ => rootWeight_nonneg q) (by norm_num)
      _ = _ := by ring

  -- Apply the root estimate to the squarefree part of the unitary-perfect integer.
  have profile_leaf_lower {n : ℕ}
      (perfect : Erdos1052.IsUnitaryPerfect n)
      (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
      (a_min : 20 ≤ padicValNat 2 n) (e_min : 41 ≤ n.factorization 5)
      (gateP : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 5 → (if mode = 0 then decide (p ≠ 61) else if mode = 1 then decide (p ≠ 73) else decide (¬13 ∣ p+1 ∧ (7 ∣ p+1 → p = 13))) = true)
      (large : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q+1 → 5000 ≤ q) :
      ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) ∧
        (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
        (2:ℚ) ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
          ∏ q ∈ L, abundance q*profileWeight fiveLargeSourceRows q := by
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ))
    have nz := perfect.2.ne'
    have five_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_five,(dvd_pow_self 5 two_ne_zero).trans ((repeated 5).mpr rfl).2.2,nz⟩
    have simple (p : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (p5 : p ≠ 5) :
        n.factorization p = 1 := by
      have prime := Nat.prime_of_mem_primeFactors hp
      have pos := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
      by_contra h
      exact p5 ((repeated p).mp ⟨prime,p2,(prime.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
    obtain ⟨prime,balance⟩ := kernel_balance_one perfect five_mem (by decide) simple
    rw [Nat.factorization_def n Nat.prime_two] at balance
    have permits (p : ℕ) (hp : p ∈ P) : fiveLargeSourcePermitted p = true := by
      obtain ⟨erased,not_five⟩ := Finset.mem_filter.mp hp
      have pmem := Finset.mem_of_mem_erase erased
      have p2 := Finset.ne_of_mem_erase erased
      have p5 : p ≠ 5 := fun e => not_five (Finset.mem_singleton.mpr e)
      have pp := (prime p hp).1
      apply five_large_source_permitted_of_prime pp (gateP p pmem p2 p5)
      by_cases p3 : p=3
      · exact Or.inl p3
      by_cases one : p%3=1
      · exact Or.inr (Or.inl one)
      have nzmod : p%3 ≠ 0 := fun h => p3
        (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
      exact Or.inr (Or.inr (large p pmem p2 p5 (by omega)))
    obtain ⟨L,sub,leaves,bound⟩ := five_kernel_profile_leaf_bound prime balance permits
    refine ⟨L,fun q hq => prime q (sub hq),leaves,?_⟩
    have seed5 : (1+(5:ℚ)^n.factorization 5)/(5:ℚ)^n.factorization 5 =
        1+1/(5:ℚ)^n.factorization 5 := by rw [add_div,div_self (by positivity),add_comm]
    rw [seed5] at bound
    have coeff (b : ℚ) (hb : 1 ≤ b) {i j : ℕ} (h : i ≤ j) :
        1 + 1/b^j ≤ 1 + 1/b^i :=
      add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
    have weights : 0 ≤ ∏ q ∈ L, abundance q * profileWeight fiveLargeSourceRows q := by
      apply Finset.prod_nonneg
      intro p _
      exact mul_nonneg (by unfold abundance; positivity)
        (zero_le_one.trans (fiveProfile_bounds five_large_source_profile_checked p).1)
    exact bound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (coeff 2 (by norm_num) a_min) (coeff 5 (by norm_num) e_min)
        (by positivity) (by positivity)) weights)

  by_contra! h
  obtain ⟨L,prime,leaf,lower⟩ := profile_leaf_lower perfect repeated
    (by omega) e_min gateP large
  have upper := five_kernel_root_product_bound L prime leaf
  have contradiction : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ _ := mul_le_mul_of_nonneg_left upper
      (by positivity : (0:ℚ) ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41))
    _ = (4/3 : ℚ)*(5001/4999)*(1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
        fiveRootRectangle/(1-fiveRootTailLoss) := by ring
    _ < 2 := five_large_source_numeric_gap
  exact (lt_irrefl _ contradiction)


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∧ 19 ∈ n.primeFactors ∧ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → 5000 ≤ q) →
    37 ∈ n.primeFactors → 61 ∈ n.primeFactors → 73 ∈ n.primeFactors →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 13 ∣ q+1) →
    padicValNat 2 n % 12 ≠ 6 → n.factorization 5 % 8 = 4 →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∧ 19 ∈ n.primeFactors ∧ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → 5000 ≤ q) →
    37 ∈ n.primeFactors → 61 ∈ n.primeFactors → 73 ∈ n.primeFactors →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 13 ∣ q+1) →
    padicValNat 2 n % 12 ≠ 6 → 64 ∣ n.factorization 5 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1.H2 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 19 (max B C),?_⟩
  intro n perfect repeated emin esieve asieve ae ee h3 h7 trio single gap68 gap86 large
  by_cases small : padicValNat 2 n ≤ 19
  · exact small.trans (le_max_left _ _)
  have h61 : 61 ∈ n.primeFactors := by
    by_contra missing
    apply small
    refine bound_with_profile 0 perfect repeated emin ?_ large
    intro p hp _ _
    have diff : p ≠ 61 := fun h => missing (h ▸ hp)
    simpa using diff
  have h73 : 73 ∈ n.primeFactors := by
    by_contra missing
    apply small
    refine bound_with_profile 1 perfect repeated emin ?_ large
    intro p hp _ _
    have diff : p ≠ 73 := fun h => missing (h ▸ hp)
    simpa using diff
  have src : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 13 ∣ q+1 := by
    by_contra none
    apply small
    refine bound_with_profile 2 perfect repeated emin ?_ large
    intro p hp hp2 hp5
    have h13 : ¬13 ∣ p+1 := fun d => none ⟨p,hp,hp2,hp5,d⟩
    have huni := single 7 (by decide)
    obtain ⟨r,_,uniq⟩ := huni
    have eq13 := uniq 13 ⟨trio.1,by decide,by decide,by decide⟩
    have hseven : 7 ∣ p+1 → p=13 :=
      fun d => (uniq p ⟨hp,hp2,hp5,d⟩).trans eq13.symm
    change decide (¬13 ∣ p+1 ∧ (7 ∣ p+1 → p=13)) = true
    exact decide_eq_true ⟨h13,hseven⟩
  obtain ⟨primes,_,balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup perfect repeated
  obtain ⟨support,_,_,seed2,_,_,_,seed5⟩ :=
    facts primes (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 _) balance
  have mem {p : ℕ} (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (p5 : p ≠ 5) :
      p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ)) := by simp [hp,p2,p5]
  have h37' := support 37 (by decide) (by decide) (by decide) 73 (mem h73 (by decide) (by decide)) (by decide)
  have h37 : 37 ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp h37').1
  obtain ⟨s,hs,s2,s5,sd⟩ := src
  have noB : padicValNat 2 n % 12 ≠ 6 := by
    intro hh
    apply seed2 13 (by decide) (by decide) (by decide) _ s (mem hs s2 s5) sd
    simpa only [Nat.add_comm] using
      (dvd_trans (by decide : 13 ∣ 1 + 2^6) (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=6) hh))
  have noF : n.factorization 5 % 4 ≠ 2 := by
    intro hh
    apply seed5 13 (by decide) (by decide) (by decide) _ s (mem hs s2 s5) sd
    exact (by decide : 13 ∣ 1+5^2).trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2) hh)
  have e8 := esieve 8 (by decide)
  have e16 := esieve 16 (by decide)
  have e32 := esieve 32 (by decide)
  have fork : n.factorization 5 % 8 = 4 ∨ 64 ∣ n.factorization 5 := by
    obtain ⟨k,hk⟩ := ee
    omega
  have sup13 : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 13 ∣ q+1 := ⟨s,hs,s2,s5,sd⟩
  rcases fork with l | r
  · have step := hB n perfect repeated emin esieve asieve ae ee h3 h7 trio single gap68 gap86 large
      h37 h61 h73 sup13 noB l
    exact step.trans ((le_max_left B C).trans (le_max_right _ _))
  · have step := hC n perfect repeated emin esieve asieve ae ee h3 h7 trio single gap68 gap86 large
      h37 h61 h73 sup13 noB r
    exact step.trans ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H2_R2
