import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2

/-!
# A 5-adic source criterion and five compulsory exterior shifts

Credit: @manolosake. The order argument specializes @futurum-dev's PR
50885. The prime forest inequalities are due to @adammcarter. The
parent-window bounds build on @MacChan1203's note 222744 and the odd case
in PR 58465. The large-supplier estimates allow a shift to 3.
-/

namespace EvenFiveSupport

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)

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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem five_large_supplier_mandatory_primes {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (large3 : ∀ p ∈ P, 3 ∣ p+1 → 2000001≤p) (h3 : 3∈P) (a_min : 20≤a) (e_min : 41≤e) :
    ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P := by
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

  let seededProfileOK (seeded : Finset ℕ) (P : ℕ → Bool) (rows : List (ℕ × ℕ × ℚ)) : Bool :=
    rows.all fun e => decide (1 ≤ e.2.2 ∧ e.2.2 ≤ potential e.1 ∧
      (e.1 ∉ seeded → windowValue P e.2.1 (profileWeight rows) e.1 ≤ e.2.2))

  have seededProfile_bounds {seeded : Finset ℕ} {P : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (h : seededProfileOK seeded P rows = true) (p : ℕ) :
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

  have seededProfile_child {seeded : Finset ℕ} {P : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (h : seededProfileOK seeded P rows = true) {q r : ℕ}
      (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
      (div : r ∣ 1+q) (permitted : P q = true) (unseeded : r ∉ seeded) :
      abundance q*profileWeight rows q ≤ profileWeight rows r := by
    have lepot (x : ℕ) := (seededProfile_bounds h x).2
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
      exact hb.trans (eq ▸ hv.2.2 (fun mem => unseeded (eq ▸ mem)))

  let fiveRootTailLoss : ℚ := 4*(5/(4*(2:ℚ)^14)+1/(4*(5:ℚ)^6))

  have charge_eq_one_add_inv {p : ℕ} (pos : 0<p) :
      abundance p = 1+1/(p:ℚ) := by
    unfold abundance
    rw [add_div,div_self (by exact_mod_cast pos.ne')]

  have five_weighted_leaf_with_exceptions {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (checked : seededProfileOK seeded allowed rows = true) {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*5^e*(∏ p ∈ P, p))
      (permitted : ∀ p ∈ P, allowed p = true)
      (exceptionPay : ∀ p ∈ P, ∀ r ∈ seeded, r ∣ 1+p →
        abundance p*profileWeight rows p ≤ profileWeight rows r) :
      ∃ L : Finset ℕ, L ⊆ P ∧
        (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
        (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
          ∏ q ∈ L, abundance q*profileWeight rows q := by
    let β (p : ℕ) := abundance p*profileWeight rows p
    have hB (p : ℕ) (hp : p ∈ P) :
        1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
      have bounds := seededProfile_bounds checked p
      have p2 : 2<p := by have := (prime p hp).1.two_le; have := (prime p hp).2; omega
      have apos : 0≤abundance p := by unfold abundance; positivity
      constructor
      · rw [← charge_eq_one_add_inv (prime p hp).1.pos]
        exact le_mul_of_one_le_right apos bounds.1
      · change abundance p*profileWeight rows p ≤ terminalFactor p
        rw [← charge_eq p2]
        exact mul_le_mul_of_nonneg_left bounds.2 apos
    have h4 (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (div : r ∣ p+1) :
        (1+1/(r:ℚ))*β p ≤ β r := by
      have d : r ∣ 1+p := by simpa only [Nat.add_comm 1 p] using div
      have step : abundance p * profileWeight rows p ≤ profileWeight rows r := by
        by_cases special : r ∈ seeded
        · exact exceptionPay p hp r special d
        · exact seededProfile_child checked (prime p hp).1 (prime p hp).2
            (prime r hr).1 (prime r hr).2 d (permitted p hp) special
      have nonneg : 0≤abundance r := by unfold abundance; positivity
      have scaled := mul_le_mul_of_nonneg_left step nonneg
      simpa only [β,charge_eq_one_add_inv (prime r hr).1.pos] using scaled
    obtain ⟨L,sub,leaves,bound⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen prime
        (fun c cp div => Finset.mem_singleton.mpr
          ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_five).mp (cp.dvd_of_dvd_pow div))) (by positivity) balance β hB
        (fun p hp r hr div _ _ => h4 p hp r hr div)
    refine ⟨L,sub,?_,?_⟩
    · intro q hq c cp odd div
      exact Finset.mem_singleton.mp (leaves q hq c cp odd div)
    · simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,β] using bound

  let rootWeight (rows : List (ℕ × ℕ × ℚ)) (q : ℕ) : ℚ :=
    abundance q * profileWeight rows q

  let fiveProfileRootFactor (rows : List (ℕ × ℕ × ℚ)) (i j : ℕ) : ℚ :=
    let p := 2^i*5^j-1
    if Odd (i+j) then
      if p≤2000 then
        if p.Prime then rootWeight rows p else 1
      else if permittedParent 1 ∅ p then terminalFactor p else 1
    else 1

  let fiveFilteredRootFactor (keep : ℕ → Bool) (rows : List (ℕ × ℕ × ℚ)) (i j : ℕ) : ℚ :=
    if keep (2^i*5^j-1) then fiveProfileRootFactor rows i j else 1

  let fiveFilteredRootRectangle (keep : ℕ → Bool) (rows : List (ℕ × ℕ × ℚ)) : ℚ :=
    ∏ i ∈ Finset.Icc 1 14, ∏ j ∈ Finset.range 7, fiveFilteredRootFactor keep rows i j

  have rootWeight_nonneg {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : seededProfileOK seeded allowed rows = true) (q : ℕ) : 0 ≤ rootWeight rows q :=
    mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds checked q).1)

  have rootWeight_one {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : seededProfileOK seeded allowed rows = true) {q : ℕ} (hq : 0 < q) : 1 ≤ rootWeight rows q := by
    have pos : (0 : ℚ) < q := by exact_mod_cast hq
    apply one_le_mul_of_one_le_of_one_le _ (seededProfile_bounds checked q).1
    unfold abundance
    exact (one_le_div pos).mpr (by linarith)

  have rootWeight_le {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : seededProfileOK seeded allowed rows = true) {q : ℕ} (hq : 2 < q) : rootWeight rows q ≤ terminalFactor q := by
    rw [← charge_eq hq]
    exact mul_le_mul_of_nonneg_left (seededProfile_bounds checked q).2
      (by unfold abundance; positivity)

  have rootFactor_one {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : seededProfileOK seeded allowed rows = true) (k j : ℕ) : 1 ≤ fiveProfileRootFactor rows k j := by
    unfold fiveProfileRootFactor
    dsimp only
    split_ifs with ho hcut hp
    · exact rootWeight_one checked hp.pos
    · rfl
    · unfold terminalFactor
      have h : (1 : ℚ) < ↑(2^k*5^j-1 : ℕ) := by exact_mod_cast (by omega : 1 < 2^k*5^j-1)
      exact (one_le_div (by linarith)).mpr (by linarith)
    · rfl
    · rfl

  have rootWeight_le_factor {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : seededProfileOK seeded allowed rows = true) {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) : rootWeight rows q ≤ fiveProfileRootFactor rows k j := by
    have ep : 2^k*5^j-1=q := by omega
    have allowed := permittedParent_of_prime (c:=1) (D:=∅) hq hq.not_dvd_one (by simp)
    simp only [fiveProfileRootFactor, ep, if_pos ho, if_pos hq, allowed, if_true]
    split
    · exact le_rfl
    · exact rootWeight_le checked (lt_of_le_of_ne hq.two_le hq2.symm)

  have filteredFactor_one {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : seededProfileOK seeded allowed rows = true)
      (keep : ℕ → Bool) (k j : ℕ) : 1 ≤ fiveFilteredRootFactor keep rows k j := by
    unfold fiveFilteredRootFactor
    split
    · exact rootFactor_one checked k j
    · exact le_rfl

  have rootWeight_le_filtered {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} {keep : ℕ → Bool} (checked : seededProfileOK seeded allowed rows = true)
      {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (kept : keep q = true)
      (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) :
      rootWeight rows q ≤ fiveFilteredRootFactor keep rows k j := by
    unfold fiveFilteredRootFactor
    rw [show 2^k*5^j-1=q by omega, kept, if_pos rfl]
    exact rootWeight_le_factor checked hq hq2 ho he

  have rectangle_root_product {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} {keep : ℕ → Bool} (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
      (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
      (kept : ∀ q ∈ S, keep q = true)
      (index : ∀ q ∈ S, 1 ≤ K q ∧ K q ≤ 14 ∧ J q < 7 ∧
        Odd (K q + J q) ∧ q+1=2^(K q)*5^(J q)) :
      ∏ q ∈ S, rootWeight rows q ≤ fiveFilteredRootRectangle keep rows := by
    classical
    let key (q : ℕ) := (K q, J q)
    let F (x : ℕ × ℕ) := fiveFilteredRootFactor keep rows x.1 x.2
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
      _ ≤ ∏ q ∈ S, F (key q) := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
        (fun q hq => rootWeight_le_filtered checked (hp q hq).1 (hp q hq).2 (kept q hq)
          (index q hq).2.2.2.1 (index q hq).2.2.2.2)
      _ = ∏ x ∈ S.image key, F x := (Finset.prod_image inj).symm
      _ ≤ ∏ x ∈ (Finset.Icc 1 14) ×ˢ (Finset.range 7), F x :=
        Finset.prod_le_prod_of_subset_of_one_le sub
          (fun x _ => zero_le_one.trans (filteredFactor_one checked keep x.1 x.2)) (fun x _ _ => filteredFactor_one checked keep x.1 x.2)
      _ = _ := Finset.prod_product _ _ F

  let fiberCap (j : ℕ) : ℚ :=
    let u : ℕ := 2^14*5^j
    (u : ℚ)/((u : ℚ)-2)

  have large_first_index_product {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
      (hp : ∀ q ∈ S, 2 < q)
      (index : ∀ q ∈ S, 14 < K q ∧ J q < 7 ∧ q+1=2^(K q)*5^(J q)) :
      ∏ q ∈ S, rootWeight rows q ≤ ∏ j ∈ Finset.range 7, fiberCap j := by
    classical
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range 7) (g := J)
      (fun q hq => Finset.mem_range.mpr (index q hq).2.1) (rootWeight rows)]
    refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) ?_
    intro j _
    let T := S.filter fun q => J q = j
    have sub : T ⊆ S := Finset.filter_subset _ _
    calc
      _ ≤ ∏ q ∈ T, terminalFactor q := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
        (fun q hq => rootWeight_le checked (hp q (sub hq)))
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

  have product_non_three {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} {keep : ℕ → Bool} (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ)
      (prime : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
      (kept : ∀ q ∈ S, keep q = true)
      (ne_three : ∀ q ∈ S, q ≠ 3)
      (leaf : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
      ∏ q ∈ S, rootWeight rows q ≤ fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss) := by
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
    have rect := rectangle_root_product checked D K J (fun q hq => prime q (csub (dsub hq)))
      (fun q hq => kept q (csub (dsub hq))) (by
      intro q hq
      obtain ⟨hk, ho, he⟩ := form q (csub (dsub hq))
      exact ⟨hk, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (dsub hq)).2, ho, he⟩)
    have tailK := large_first_index_product checked T K J (fun q hq => gt q (csub (tsub hq))) (by
      intro q hq
      exact ⟨lt_of_not_ge (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (tsub hq)).2,
        (form q (csub (tsub hq))).2.2⟩)
    have tailJ : ∏ q ∈ Z, rootWeight rows q ≤ (5:ℚ)^7/((5:ℚ)^7-3) := by
      refine (Finset.prod_le_prod (g := terminalFactor) (fun q _ => rootWeight_nonneg checked q)
        (fun q hq => rootWeight_le checked (gt q (zsub hq)))).trans ?_
      apply zleaf_bound (z := 5) (by decide) 7 (by decide)
      intro q hq
      obtain ⟨hk, _, he⟩ := form q (zsub hq)
      exact ⟨K q, J q, hk, le_of_not_gt (Finset.mem_filter.mp hq).2, he⟩
    have nn (U : Finset ℕ) : 0 ≤ ∏ q ∈ U, rootWeight rows q := Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q
    have rect_nn := (nn D).trans rect
    have cap_nn := (nn T).trans tailK
    have caps : (∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3)) ≤
        1/(1-fiveRootTailLoss) := by decide +kernel
    calc
      _ = (∏ q ∈ C, rootWeight rows q)*(∏ q ∈ Z, rootWeight rows q) :=
        (Finset.prod_filter_mul_prod_filter_not S (fun q => J q < 7) (rootWeight rows)).symm
      _ = ((∏ q ∈ D, rootWeight rows q)*(∏ q ∈ T, rootWeight rows q))*(∏ q ∈ Z, rootWeight rows q) := by
        rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q ≤ 14) (rootWeight rows)]
      _ ≤ (fiveFilteredRootRectangle keep rows*(∏ j ∈ Finset.range 7, fiberCap j))*((5:ℚ)^7/((5:ℚ)^7-3)) :=
        mul_le_mul (mul_le_mul rect tailK (nn T) rect_nn) tailJ (nn Z) (mul_nonneg rect_nn cap_nn)
      _ = fiveFilteredRootRectangle keep rows*((∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3))) := mul_assoc _ _ _
      _ ≤ fiveFilteredRootRectangle keep rows*(1/(1-fiveRootTailLoss)) := mul_le_mul_of_nonneg_left caps rect_nn
      _ = _ := by ring

  have five_filtered_seeded_root_product_bound {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)} {keep : ℕ → Bool} (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
      (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
      (kept : ∀ q ∈ L, keep q = true)
      (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
      (∏ q ∈ L, abundance q*profileWeight rows q) ≤
        (abundance 3*profileWeight rows 3)*fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss) := by
    classical
    let S := L.filter fun q => ¬q=3
    have sub : S ⊆ L := Finset.filter_subset _ _
    have rest := product_non_three checked S (fun q hq => prime q (sub hq)) (fun q hq => kept q (sub hq))
      (fun _ hq => (Finset.mem_filter.mp hq).2) (fun q hq => leaf q (sub hq))
    have three : ∏ q ∈ L.filter (fun q => q=3), rootWeight rows q ≤ (abundance 3*profileWeight rows 3) := by
      rw [Finset.filter_eq']
      split_ifs
      · rw [Finset.prod_singleton]
      · rw [Finset.prod_empty]
        exact rootWeight_one checked (by decide)
    calc
      _ = (∏ q ∈ L.filter (fun q => q=3), rootWeight rows q)*(∏ q ∈ S, rootWeight rows q) :=
        (Finset.prod_filter_mul_prod_filter_not L (fun q => q=3) (rootWeight rows)).symm
      _ ≤ (abundance 3*profileWeight rows 3)*(fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss)) :=
        mul_le_mul three rest (Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) (rootWeight_nonneg checked 3)
      _ = _ := by ring

  have five_filtered_profile_with_exceptions {seeded : Finset ℕ} {allowed keep : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (checked : seededProfileOK seeded allowed rows = true)
      (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight rows 3)*
        fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss)) < 2)
      {a e : ℕ} {P : Finset ℕ} (a_min : 20≤a) (e_min : 41≤e)
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*5^e*(∏ p ∈ P, p))
      (permitted : ∀ p ∈ P, allowed p = true)
      (kept : ∀ p ∈ P, keep p = true)
      (exceptionPay : ∀ p ∈ P, ∀ r ∈ seeded, r ∣ 1+p →
        abundance p*profileWeight rows p ≤ profileWeight rows r) : False := by
    obtain ⟨L,sub,leaves,lower⟩ := five_weighted_leaf_with_exceptions checked prime balance permitted exceptionPay
    have upper := five_filtered_seeded_root_product_bound checked L (fun p hp => prime p (sub hp))
      (fun p hp => kept p (sub hp)) leaves
    have weight_pos : 0 ≤ ∏ q ∈ L, abundance q*profileWeight rows q :=
      Finset.prod_nonneg fun p _ => mul_nonneg (by unfold abundance; positivity)
        (zero_le_one.trans (seededProfile_bounds checked p).1)
    have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
      rw [add_div,div_self (by positivity),add_comm]
    rw [seed5] at lower
    have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
      add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
    have inequality : (2:ℚ) < 2 := calc
      (2:ℚ) ≤ _ := lower
      _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*(∏ q ∈ L, abundance q*profileWeight rows q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) a_min)
          (coeff 5 (by norm_num) e_min) (by positivity) (by positivity)) weight_pos
      _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
      _ < _ := gap
    exact lt_irrefl _ inequality

  let largeCoreGate (m p : ℕ) : Bool :=
    decide (p=3 ∨ p%3=1 ∨ 2000001≤p) && permittedParent 1 ∅ p &&
      decide (p≤37 ∨ ¬37 ∣ p) && decide (p≤41 ∨ ¬41 ∣ p) && decide (p≤43 ∨ ¬43 ∣ p) &&
      decide (p≠m) && decide (¬m ∣ p+1) && decide (m=13 ∨ p=13 ∨ ¬7 ∣ p+1)

  let largeMissingRows (m : ℕ) : List (ℕ × ℕ × ℚ) :=
    match m with
    | 13 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 6, 49/48⟩]
    | 37 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 1, 56/51⟩, ⟨13, 3, 52/51⟩,
        ⟨19, 3, 76/75⟩, ⟨31, 1, 248/243⟩, ⟨61, 3, 244/243⟩]
    | 61 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 9, 310/309⟩, ⟨37, 1, 740/729⟩,
        ⟨73, 9, 730/729⟩, ⟨103, 3, 412/411⟩, ⟨127, 9, 1270/1269⟩]
    | 73 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 380/369⟩, ⟨31, 1, 248/243⟩, ⟨37, 9, 370/369⟩,
        ⟨61, 3, 244/243⟩, ⟨79, 1, 1264/1251⟩, ⟨103, 3, 412/411⟩,
        ⟨127, 9, 1270/1269⟩, ⟨157, 1, 1256/1251⟩, ⟨313, 3, 1252/1251⟩]
    | 103 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 1, 2366/2187⟩, ⟨13, 16, 2197/2187⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 1, 1264/1251⟩,
        ⟨127, 9, 1270/1269⟩, ⟨157, 1, 1256/1251⟩, ⟨199, 1, 2587/2580⟩,
        ⟨313, 3, 1252/1251⟩, ⟨337, 1, 4381/4374⟩, ⟨397, 12, 5161/5160⟩,
        ⟨487, 9, 4870/4869⟩, ⟨673, 12, 8749/8748⟩]
    | 127 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 1, 1264/1251⟩,
        ⟨103, 3, 412/411⟩, ⟨157, 1, 1256/1251⟩, ⟨199, 1, 2587/2580⟩,
        ⟨313, 3, 1252/1251⟩, ⟨397, 12, 5161/5160⟩, ⟨487, 9, 4870/4869⟩]
    | 157 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 3, 316/315⟩,
        ⟨103, 3, 412/411⟩, ⟨127, 9, 1270/1269⟩, ⟨199, 1, 2587/2580⟩,
        ⟨397, 12, 5161/5160⟩, ⟨487, 9, 4870/4869⟩]
    | 199 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 1, 1264/1251⟩,
        ⟨103, 3, 412/411⟩, ⟨127, 9, 1270/1269⟩, ⟨157, 1, 1256/1251⟩,
        ⟨313, 3, 1252/1251⟩, ⟨487, 9, 4870/4869⟩]
    | 313 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 1, 8960/8229⟩, ⟨13, 7, 640/633⟩,
        ⟨19, 1, 30400/29169⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 29600/29169⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 12, 29200/29169⟩, ⟨79, 1, 1975/1962⟩,
        ⟨103, 7, 8240/8229⟩, ⟨127, 12, 50800/50769⟩, ⟨157, 24, 3925/3924⟩,
        ⟨199, 1, 2587/2580⟩, ⟨397, 12, 5161/5160⟩, ⟨487, 9, 4870/4869⟩,
        ⟨499, 1, 7984/7971⟩, ⟨823, 9, 8230/8229⟩, ⟨997, 1, 7976/7971⟩,
        ⟨1249, 3, 4996/4995⟩, ⟨1279, 1, 20464/20451⟩, ⟨1459, 1, 29180/29169⟩,
        ⟨1993, 3, 7972/7971⟩, ⟨1999, 3, 7996/7995⟩, ⟨2539, 1, 50780/50769⟩,
        ⟨2557, 1, 20456/20451⟩, ⟨2917, 9, 29170/29169⟩, ⟨5023, 9, 50230/50229⟩,
        ⟨5077, 9, 50770/50769⟩, ⟨5113, 3, 20452/20451⟩, ⟨6907, 9, 69070/69069⟩]
    | 499 => [
        ⟨3, 0, 1000001/1000000⟩, ⟨7, 1, 8960/8229⟩, ⟨13, 7, 640/633⟩,
        ⟨19, 1, 30400/29169⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 29600/29169⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 12, 29200/29169⟩, ⟨79, 1, 10112/10011⟩,
        ⟨103, 7, 8240/8229⟩, ⟨127, 12, 17780/17769⟩, ⟨157, 1, 10048/10011⟩,
        ⟨199, 1, 2587/2580⟩, ⟨313, 6, 10016/10011⟩, ⟨397, 12, 5161/5160⟩,
        ⟨487, 9, 4870/4869⟩, ⟨823, 9, 8230/8229⟩, ⟨1249, 3, 4996/4995⟩,
        ⟨1459, 1, 29180/29169⟩, ⟨1999, 3, 7996/7995⟩, ⟨2503, 3, 10012/10011⟩,
        ⟨2539, 1, 17773/17769⟩, ⟨2917, 9, 29170/29169⟩, ⟨5077, 6, 35539/35538⟩]
    | _ => []

  let largeTestedPrimes : List ℕ := [13, 37, 61, 73, 103, 127, 157, 199, 313, 499]

  have large_missing_certificates (m : ℕ) (hm : m ∈ largeTestedPrimes) :
      profileWeight (largeMissingRows m) 3 = 1000001/1000000 ∧
      seededProfileOK {3} (largeCoreGate m) (largeMissingRows m) = true ∧
      (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
        ((abundance 3*profileWeight (largeMissingRows m) 3)*
        fiveFilteredRootRectangle (fun p => decide (p≠m)) (largeMissingRows m)/(1-fiveRootTailLoss)) < 2 := by
    simp only [largeTestedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

  have large_core_member {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
      (large3 : ∀ p ∈ P, 3 ∣ p+1 → 2000001≤p) (a_min : 20≤a) (e_min : 41≤e)
      {m : ℕ} (hm : m ∈ largeTestedPrimes) (given13 : m=13 ∨ 13 ∈ P) : m ∈ P := by
    by_contra absent
    have specs : m.Prime ∧ m≠2 ∧ m ∉ ({5} : Finset ℕ) := by
      simp only [largeTestedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    obtain ⟨close, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
    obtain ⟨threeWeight,checked,gap⟩ := large_missing_certificates m hm
    apply five_filtered_profile_with_exceptions (seeded := {3}) (allowed := largeCoreGate m)
      (keep := fun p => decide (p≠m)) (rows := largeMissingRows m) (a := a) (e := e) (P := P)
      checked gap a_min e_min prime balance _ (fun p hp => decide_eq_true (fun eq => absent (eq ▸ hp))) _
    · intro p hp
      have pp := (prime p hp).1
      have gate (d : ℕ) (hd : 2≤d) : p≤d ∨ ¬d ∣ p := by
        by_cases le : p≤d
        · exact Or.inl le
        · refine Or.inr fun div => ?_
          rcases (Nat.dvd_prime pp).mp div with one | eq <;> omega
      have mod3 : p=3 ∨ p%3=1 ∨ 2000001≤p := by
        by_cases eq : p=3
        · exact Or.inl eq
        have nzero : p%3 ≠ 0 := fun z => eq
          (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)).symm)
        by_cases rem : p%3=1
        · exact Or.inr (Or.inl rem)
        · exact Or.inr (Or.inr (large3 p hp (by omega)))
      have seven : m=13 ∨ p=13 ∨ ¬7 ∣ p+1 := by
        rcases given13 with eq | h13
        · exact Or.inl eq
        · refine Or.inr (or_iff_not_imp_left.mpr fun ne div => ne ?_)
          exact unique 7 (by decide) (by decide) (by decide) p hp 13 h13 div (by decide)
      simp only [largeCoreGate, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨mod3, permittedParent_of_prime pp pp.not_dvd_one (by simp)⟩,
        gate 37 (by decide)⟩,gate 41 (by decide)⟩,gate 43 (by decide)⟩,
        fun eq => absent (eq ▸ hp)⟩,fun div => absent (close m specs.1 specs.2.1 specs.2.2 p hp div)⟩,seven⟩
    · intro p hp r hr div
      obtain rfl := Finset.mem_singleton.mp hr
      have size := large3 p hp (by simpa only [Nat.add_comm 1 p] using div)
      have big : (2000001:ℚ) ≤ (p:ℚ) := by exact_mod_cast size
      have p2 : 2<p := by omega
      calc
        abundance p*profileWeight (largeMissingRows m) p ≤ abundance p*potential p :=
          mul_le_mul_of_nonneg_left (seededProfile_bounds checked p).2 (by unfold abundance; positivity)
        _ = terminalFactor p := charge_eq p2
        _ ≤ 1000001/1000000 := by
          unfold terminalFactor
          apply (div_le_iff₀ (by linarith)).mpr
          linarith
        _ = profileWeight (largeMissingRows m) 3 := threeWeight.symm
  have h13 : 13 ∈ P := large_core_member prime balance large3 a_min e_min (by decide) (Or.inl rfl)
  have forced (m : ℕ) (hm : m ∈ largeTestedPrimes) : m ∈ P :=
    large_core_member prime balance large3 a_min e_min hm (Or.inr h13)
  obtain ⟨close, _, _, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have h7 := close 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h19 := close 19 (by decide) (by decide) (by decide) 37 (forced 37 (by decide)) (by decide)
  have h31 := close 31 (by decide) (by decide) (by decide) 61 (forced 61 (by decide)) (by decide)
  have h79 := close 79 (by decide) (by decide) (by decide) 157 (forced 157 (by decide)) (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | assumption | exact forced _ (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem double_divisor {d e : ℕ} (pos : 0<d) (div : d ∣ e)
    (exclude : e%(2*d)≠d) : 2*d ∣ e := by
  obtain ⟨k,rfl⟩ := div
  rcases Nat.even_or_odd k with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact ⟨i,by ring⟩
  · exfalso
    apply exclude
    rw [show d*(2*i+1)=d+2*d*i by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : d<2*d)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_binary_sieve_divisor {a : ℕ} (four : 4 ∣ a)
    (sieve : ∀ r : ℕ, 2≤r → r<20 → a % 2^(r+1) ≠ 2^r) : 2^20 ∣ a := by
  have step (j : ℕ) (top : j+2≤20) : 2^(j+2) ∣ a := by
    induction j with
    | zero => exact four
    | succ j ih =>
      have prev := ih (by omega)
      have exc := sieve (j+2) (by omega) (by omega)
      have eq : 2^(j+2+1)=2*2^(j+2) := by rw [pow_succ,mul_comm]
      rw [eq] at exc
      simpa only [Nat.succ_eq_add_one,show j+1+2=j+2+1 by omega,eq] using
        double_divisor (by positivity : 0<2^(j+2)) prev exc
  exact step 18 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_binary_order_divisor {q a v : ℕ} (prime : q.Prime) (odd : q≠2)
    (factor : q ∣ 2^a+1) (div : 2^v ∣ a) : 2^(v+1) ∣ q-1 := by
  have : Fact q.Prime := ⟨prime⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have neg_one_ne : (-1:ZMod q) ≠ 1 := by
    intro eq
    have zero : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -eq
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp zero))
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr factor
  push_cast at zero
  obtain ⟨m,hm⟩ := div
  have hx : ((2:ZMod q)^m)^(2^v) = -1 := by
    rw [← pow_mul,mul_comm,←hm]
    linear_combination zero
  have hx0 : (2:ZMod q)^m ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by norm_num))] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have h1 : ¬ ((2:ZMod q)^m)^(2^v)=1 := by rw [hx]; exact neg_one_ne
  have h2 : ((2:ZMod q)^m)^(2^(v+1))=1 := by rw [pow_succ,pow_mul,hx]; norm_num
  rw [← orderOf_eq_prime_pow h1 h2]
  exact ZMod.orderOf_dvd_card_sub_one hx0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem deep_supplier_size {q : ℕ} (qp : q.Prime) (qm : q%3=2)
    (not9 : ¬9 ∣ q+1) (power : 2097152 ∣ q-1) : 104857601≤q := by
  obtain ⟨t,ht⟩ := power
  have qpos := qp.pos
  have repr : q=2097152*t+1 := by omega
  by_contra! small
  have lt : t<50 := by omega
  let divisors : List ℕ := [5,11,97,37,7,647,17,107,6011,13]
  have cert : ∀ i : Fin 50, (2097152*i.val+1)%3=2 → ¬9 ∣ (2097152*i.val+1)+1 →
      divisors.any (fun d => decide (1<d ∧ d<2097152*i.val+1 ∧ d ∣ 2097152*i.val+1)) = true := by
    decide +kernel
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (cert ⟨t,lt⟩ (repr ▸ qm) (repr ▸ not9))
  obtain ⟨d1,less,dv⟩ := of_decide_eq_true hd
  change d<2097152*t+1 at less
  change d∣2097152*t+1 at dv
  rw [←repr] at less dv
  rcases (Nat.dvd_prime qp).mp dv with one | eq <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_deep_binary_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (pos : 0<a) (four : 4 ∣ a)
    (sieve : ∀ r : ℕ, 2≤r → r<20 → a % 2^(r+1) ≠ 2^r) :
    ∃ q ∈ P, q.Prime ∧ q ∣ 2^a+1 ∧ q%3=2 ∧ 2^21 ∣ q-1 ∧
      104857601≤q ∧ ∀ p ∈ P, 3 ∣ p+1 → p=q := by
  obtain ⟨k,hk⟩ := four
  have pow3 := (show 2^4 ≡ 1 [MOD 3] by decide).pow k
  have pow5 := (show 2^4 ≡ 1 [MOD 5] by decide).pow k
  rw [←pow_mul,←hk,one_pow] at pow3 pow5
  change 2^a%3=1 at pow3
  change 2^a%5=1 at pow5
  obtain ⟨q,qp,qd,qm⟩ := exists_prime_mod3 (2^a+1) (by omega)
  have q2 : q ≠ 2 := by
    rintro rfl
    have d := dvd_pow_self 2 pos.ne'
    have one := (Nat.dvd_add_right d).mp qd
    omega
  have q5 : q ∉ ({5}:Finset ℕ) := by
    intro mem
    obtain rfl := Finset.mem_singleton.mp mem
    omega
  obtain ⟨_,seed,unique,_,_,square,_,_⟩ := facts prime (hK5 e) balance
  have hq := seed q qp q2 q5 qd
  have not9 := square 3 (by decide) (by decide) (by decide) q hq
  have power := five_binary_order_divisor qp q2 qd (five_binary_sieve_divisor ⟨k,hk⟩ sieve)
  refine ⟨q,hq,qp,qd,qm,power,?_,fun p hp div =>
    unique 3 (by decide) (by decide) (by decide) p hp q hq div (by omega)⟩
  exact deep_supplier_size qp qm not9 power

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_deep_binary_mandatory {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (four : 4 ∣ a)
    (sieve : ∀ r : ℕ, 2≤r → r<20 → a % 2^(r+1) ≠ 2^r) :
    ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P ∧
    ∃ q ∈ P, q.Prime ∧ q ∣ 2^a+1 ∧ q%3=2 ∧ 2^21 ∣ q-1 ∧
      104857601≤q ∧ ∀ p ∈ P, 3 ∣ p+1 → p=q := by
  obtain ⟨q,hq,qp,qd,qm,power,large,unique⟩ := five_deep_binary_supplier prime balance (by omega) four sieve
  have h3 := (facts prime (hK5 e) balance).1 3 (by decide) (by decide) (by decide) q hq (by omega)
  have large3 (p : ℕ) (hp : p∈P) (div : 3 ∣ p+1) : 2000001≤p := by
    rw [unique p hp div]
    omega
  exact ⟨five_large_supplier_mandatory_primes prime balance large3 h3 a_min e_min,
    q,hq,qp,qd,qm,power,large,unique⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_deep_exterior_suppliers {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (dyadic : 2^20 ∣ a) (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (large : 104857601≤q) (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    ∀ c ∈ ({61,103,127,199,499}:Finset ℕ), ∃ p ∈ P,
      p ∉ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ∧
      ∃ k : ℕ, p+1=c*k ∧ (p=q ∨ k%6=2) ∧ (c=61 → 487≤p) ∧ (c=103 → 823≤p) ∧
        (c=127 → 2539≤p) ∧ (c=199 → 397≤p) ∧ (c=499 → p=997 ∨ 12973≤p) := by
  let S : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  let E : Finset ℕ := {61,103,127,199,499}
  have data : ∀ c ∈ E, c∈S ∧ c.Prime ∧ c≠2 ∧ c%24≠1 ∧ c%6=1 ∧ 61≤c ∧ c≤499 := by decide +kernel
  have outside : ∀ p ∈ S, ∀ c ∈ E, ¬c ∣ p+1 := by decide +kernel
  have check : ∀ c ∈ E, ∀ i : Fin 26, i.val%6=2 → ¬7∣i.val → (c*i.val-1).Prime →
      (c=61 → 8≤ i.val) ∧ (c=103 → 8≤ i.val) ∧ (c=127 → 20≤ i.val) ∧
      (c=199 → 2≤ i.val) ∧ (c=499 → i.val=2) := by decide +kernel
  intro c hc
  obtain ⟨hcS,cp,c2,c24,c6,lo,hi⟩ := data c hc
  have cpP := core hcS
  have rhs : c ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) :=
    (Finset.dvd_prod_of_mem (fun p => p) cpP).mul_left _
  rw [←balance] at rhs
  have notTwo : ¬c ∣ 2^a+1 := by
    intro div
    have powDiv : 2097152 ∣ c-1 := five_binary_order_divisor cp c2 div dyadic
    have lower := Nat.le_of_dvd (by omega : 0<c-1) powDiv
    omega
  have notFive : ¬c ∣ 1+5^e := fun dv => c24 (seed5 c cp c2 dv)
  rcases cp.dvd_mul.mp rhs with d | d
  · rcases cp.dvd_mul.mp d with d | d
    · exact (notTwo d).elim
    · exact (notFive d).elim
  obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff cp.prime _).mp d
  have ex : p∉S := fun h => outside p h c hc dv
  obtain ⟨k,eq⟩ := dv
  refine ⟨p,hp,ex,k,eq,?_⟩
  by_cases pq : p=q
  · have far : 104857601≤p := pq ▸ large
    exact ⟨Or.inl pq,by omega,by omega,by omega,by omega,by omega⟩
  have p3 : p≠3 := fun h => ex (h ▸ (show 3∈S by decide))
  have pp := (prime p hp).1
  have pr3 : p%3≠0 := fun z => p3
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)).symm)
  have ind : ¬3 ∣ p+1 := fun dv => pq (unique p hp dv)
  have pm3 : p%3=1 := by omega
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (prime p hp).2)
  have table : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  have pm6 := table ⟨p%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd p (by decide : 2∣6)).trans odd)
    ((Nat.mod_mod_of_dvd p (by decide : 3∣6)).trans pm3)
  change p%6=1 at pm6
  have eq6 : (p+1)%6=(c%6*(k%6))%6 := by rw [eq,Nat.mul_mod]
  rw [c6] at eq6
  have km : k%6=2 := by omega
  refine ⟨Or.inr km,?_⟩
  by_cases big : 26≤k
  · exact ⟨fun h => by subst c; omega, fun h => by subst c; omega,
      fun h => by subst c; omega,fun h => by subst c; omega, fun h => by subst c; omega⟩
  have unused : ¬7∣k := by
    intro d7
    have div7 : 7∣p+1 := eq ▸ dvd_mul_of_dvd_right d7 c
    have h13 := core (show 13∈S by decide)
    have same := (facts prime (hK5 e) balance).2.2.1 7 (by decide) (by decide) (by decide)
      p hp 13 h13 div7 (by decide)
    exact ex (same ▸ (show 13∈S by decide))
  have repr : c*k-1=p := by omega
  obtain ⟨b61,b103,b127,b199,b499⟩ := check c hc ⟨k,by omega⟩ km unused (repr.symm ▸ pp)
  change (c=61 → 8≤k) at b61
  change (c=103 → 8≤k) at b103
  change (c=127 → 20≤k) at b127
  change (c=199 → 2≤k) at b199
  change (c=499 → k=2) at b499
  exact ⟨fun h => by have := b61 h; subst c; omega,fun h => by have := b103 h; subst c; omega,
    fun h => by have := b127 h; subst c; omega,fun h => by have := b199 h; subst c; omega,
    fun h => by have := b499 h; subst c; omega⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem simple_product_lt {a e : ℕ} {P D : Finset ℕ} (sub : D⊆P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ D, (p+1)) < 2*(∏ p ∈ D, p) := by
  let T := P \ D
  have hs : (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) = ∏ p ∈ P, (p+1) := Finset.prod_sdiff sub
  have hp : (∏ p ∈ T, p)*(∏ p ∈ D, p) = ∏ p ∈ P, p := Finset.prod_sdiff sub
  have hle : (∏ p ∈ T, p) ≤ ∏ p ∈ T, (p+1) := Finset.prod_le_prod' fun p _ => by omega
  have hpos : 0 < (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  by_contra! bad
  have upper : 2*(∏ p ∈ P, p) ≤ ∏ p ∈ P, (p+1) := by
    calc
      _ = (∏ p ∈ T, p)*(2*(∏ p ∈ D, p)) := by rw [←hp]; ring
      _ ≤ (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := Nat.mul_le_mul hle bad
      _ = _ := hs
  have strict : 2^a*5^e < (2^a+1)*(1+5^e) := by
    calc
      2^a*5^e < (2^a+1)*5^e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ (2^a+1)*(1+5^e) := Nat.mul_le_mul_left _ (by omega)
  have contra : 2^(a+1)*5^e*(∏ p ∈ P, p) < (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    calc
      _ = (2^a*5^e)*(2*(∏ p ∈ P, p)) := by rw [pow_succ]; ring
      _ ≤ (2^a*5^e)*(∏ p ∈ P, (p+1)) := Nat.mul_le_mul_left _ upper
      _ < _ := Nat.mul_lt_mul_of_pos_right strict (hs ▸ hpos)
  exact (Nat.lt_irrefl _) (balance ▸ contra)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_double_seed_clearance {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (binary : a%36=18) (five : e%8=4) :
    ∀ p : ℕ, p≤623 → (p∈P ↔ p∈({3,7,11,13,19,37,79,109,157,313}:Finset ℕ)) := by
  let S : Finset ℕ := {3,7,11,13,19,37,79,109,157,313}
  obtain ⟨close,fromTwo,_,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have binaryDiv : 1+2^18 ∣ 2^a+1 := by
    simpa only [Nat.add_comm 1 (2^a)] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=18) binary
  have fromBinary (q : ℕ) (pr : q.Prime) (neq : q≠2) (q5 : q∉({5}:Finset ℕ))
      (dv : q ∣ 1+2^18) : q∈P := fromTwo q pr neq q5 (dv.trans binaryDiv)
  have h13 := fromBinary 13 (by decide) (by decide) (by decide) (by decide)
  have h37 := fromBinary 37 (by decide) (by decide) (by decide) (by decide)
  have h109 := fromBinary 109 (by decide) (by decide) (by decide) (by decide)
  have fromFiveSeed : 313 ∣ 1+5^e := (show 313 ∣ 1+5^4 by decide).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) five)
  have h313 := fromFive 313 (by decide) (by decide) (by decide) fromFiveSeed
  have h7 := close 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h19 := close 19 (by decide) (by decide) (by decide) 37 h37 (by decide)
  have h11 := close 11 (by decide) (by decide) (by decide) 109 h109 (by decide)
  have h3 := close 3 (by decide) (by decide) (by decide) 11 h11 (by decide)
  have h157 := close 157 (by decide) (by decide) (by decide) 313 h313 (by decide)
  have h79 := close 79 (by decide) (by decide) (by decide) 157 h157 (by decide)
  have sub : S ⊆ P := by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  intro p small
  change p∈P ↔ p∈S
  refine ⟨fun hp => ?_,fun hp => sub hp⟩
  by_contra absent
  have grew : insert p S ⊆ P := Finset.insert_subset hp sub
  have bound := simple_product_lt grew balance
  rw [Finset.prod_insert absent,Finset.prod_insert absent] at bound
  rw [show (∏ q ∈ S, (q+1))=1783783981056000 by decide +kernel] at bound
  rw [show (∏ q ∈ S, q)=893322425454459 by decide +kernel] at bound
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_binary26_five4_incompatible {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (five : e%8=4) : a%52≠26 := by
  intro binary
  have binaryDiv : 1+2^26 ∣ 2^a+1 := by
    simpa only [Nat.add_comm 1 (2^a)] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=26) binary
  have d157 := (show 157 ∣ 1+2^26 by decide).trans binaryDiv
  have d313 := (show 313 ∣ 1+5^4 by decide).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) five)
  obtain ⟨_,_,_,noShift,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  exact noShift 157 (by decide) (by decide) (by decide) d157
    313 (fromFive 313 (by decide) (by decide) (by decide) d313) (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_binary30_incompatible {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    a%60≠30 := by
  intro terminal
  have binaryDiv : 1+2^30 ∣ 2^a+1 := by
    simpa only [Nat.add_comm 1 (2^a)] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=30) terminal
  obtain ⟨_,seed,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have h13 := seed 13 (by decide) (by decide) (by decide) ((show 13 ∣ 1+2^30 by decide).trans binaryDiv)
  have h41 := seed 41 (by decide) (by decide) (by decide) ((show 41 ∣ 1+2^30 by decide).trans binaryDiv)
  exact (by decide : (13:ℕ)≠41) (unique 7 (by decide) (by decide) (by decide) 13 h13 41 h41 (by decide) (by decide))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem low_five_valuation {a : ℕ} (low : a%4=2) :
    (2^a+1).factorization 5 = 1+padicValNat 5 (a/2) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have half : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have single : padicValNat 5 5 = 1 := by rw [←Nat.factorization_def _ Nat.prime_five, Nat.prime_five.factorization_self]
  have val := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1) (by decide)
    (by decide) (by decide) half
  have power : 4^(a/2)=2^a := by rw [show 4=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  rw [one_pow,power,show 4+1=5 by decide,single] at val
  exact (Nat.factorization_def _ Nat.prime_five).trans val

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_low_supplier_parity {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    q ∣ 2^a+1 ↔ Odd (padicValNat 5 (a/2)) := by
  let F := 2^a+1
  let B := ordCompl[5] F
  let v := padicValNat 5 (a/2)
  have ff : F≠0 := by dsimp [F]; positivity
  have clean : ¬5 ∣ B := Nat.not_dvd_ordCompl Nat.prime_five ff
  have part : B ∣ F := Nat.ordCompl_dvd F 5
  have factor : 5^(1+v)*B=F := by
    rw [←show F.factorization 5=1+v from low_five_valuation low]
    exact Nat.ordProj_mul_ordCompl_eq_self F 5
  have expA : 2*(a/2)=a := by omega
  have two := (show 2^2 ≡ 1 [MOD 3] by decide).pow (a/2)
  rw [←pow_mul,expA,one_pow] at two
  have residueF : F%3=2 := by change 2^a%3=1 at two; dsimp [F]; omega
  obtain ⟨_,seed,_,_,square,_,_,_⟩ := facts prime (hK5 e) balance
  have q5 : q≠5 := fun eq => five_absent (eq ▸ hq)
  have noSquare := square q (prime q hq).1 (prime q hq).2
    (fun mem => q5 (Finset.mem_singleton.mp mem))
  have witness {t : ℕ} (dt : t ∣ B) (rm : t%3=2) : q ∣ t := by
    obtain ⟨p,pp,dp,pm⟩ := exists_prime_mod3 t rm
    have df : p ∣ F := (dp.trans dt).trans part
    have p2 : p≠2 := by
      rintro rfl
      have even : 2 ∣ 2^a := dvd_pow_self 2 (by omega : a≠0)
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right even).mp df)
    have p5 : p∉({5}:Finset ℕ) := by
      intro mem
      obtain rfl := Finset.mem_singleton.mp mem
      exact clean (dp.trans dt)
    exact (unique p (seed p pp p2 p5 df) (by omega)) ▸ dp
  have Fmod : (5^(1+v)%3*(B%3))%3=2 := (Nat.mul_mod _ _ 3).symm.trans (factor ▸ residueF)
  have period (k : ℕ) : 5^(2*k)%3=1 := by
    have cert := (show 5^2 ≡ 1 [MOD 3] by decide).pow k
    rw [←pow_mul,one_pow] at cert
    exact cert
  change q ∣ F ↔ Odd v
  rcases Nat.even_or_odd v with ev | od
  · obtain ⟨k,hk⟩ := ev
    have ev' : v=2*k := by omega
    have powM : 5^(1+v)%3=2 := by
      rw [show 1+v=2*k+1 by omega,pow_succ,Nat.mul_mod,period]
    rw [powM] at Fmod
    have bm : B%3=1 := by omega
    refine ⟨fun dq => ?_,fun odd => False.elim (by have := Nat.odd_iff.mp odd; omega)⟩
    have qb : q ∣ B := by
      rw [←factor] at dq
      rcases (prime q hq).1.dvd_mul.mp dq with d | d
      · exact (q5 ((Nat.prime_dvd_prime_iff_eq (prime q hq).1 Nat.prime_five).mp ((prime q hq).1.dvd_of_dvd_pow d))).elim
      · exact d
    obtain ⟨t,bt⟩ := qb
    have tm : t%3=2 := by
      have table : (q%3*(t%3))%3=1 := (Nat.mul_mod _ _ 3).symm.trans (bt ▸ bm)
      rw [qm] at table
      omega
    have tb : t ∣ B := ⟨q,bt.trans (Nat.mul_comm _ _)⟩
    have dqt := witness tb tm
    have bad : q*q ∣ B := bt ▸ Nat.mul_dvd_mul_left q dqt
    exact (noSquare (bad.trans part)).elim
  · refine ⟨fun _ => od,fun _ => ?_⟩
    obtain ⟨k,hk⟩ := od
    have powM : 5^(1+v)%3=1 := by rw [show 1+v=2*(k+1) by omega,period]
    rw [powM] at Fmod
    exact (witness (dvd_refl B) (by omega)).trans part

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_low_supplier_origin {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q)
    (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1) :
    (Odd (padicValNat 5 (a/2)) → q ∣ 2^a+1 ∧ q%4=1 ∧ ∀ p ∈ P, ¬q ∣ p+1) ∧
    (Even (padicValNat 5 (a/2)) → ¬q ∣ 2^a+1 ∧ ∃ p ∈ P, q ∣ p+1) := by
  have iff := five_low_supplier_parity prime five_absent balance low hq qm unique
  obtain ⟨qp,q2⟩ := prime q hq
  constructor
  · intro odd
    have div := iff.mpr odd
    have even : Even a := Nat.even_iff.mpr (by omega)
    have q4 := mod_four_of_dvd_one_add_pow_even qp q2 even
      (by simpa only [Nat.add_comm 1 (2^a)] using div : q ∣ 1+2^a)
    have q5 : q∉({5}:Finset ℕ) := fun h => five_absent ((Finset.mem_singleton.mp h) ▸ hq)
    exact ⟨div,q4,(facts prime (hK5 e) balance).2.2.2.1 q qp q2 q5 div⟩
  · intro ev
    have nt : ¬q ∣ 2^a+1 := fun d => (Nat.not_odd_iff_even.mpr ev) (iff.mp d)
    refine ⟨nt,?_⟩
    have rhs : q ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) :=
      (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
    rw [←balance] at rhs
    rcases qp.dvd_mul.mp rhs with d | d
    · rcases qp.dvd_mul.mp d with bin | five
      · exact (nt bin).elim
      · have mod24 := seed5 q qp q2 five
        omega
    · exact (Prime.dvd_finsetProd_iff qp.prime _).mp d

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_low_forty_one {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2) (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q)
    (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1) :
    (5 ∣ a → q=41 ∧ q ∣ 2^a+1 ∧ Odd (padicValNat 5 (a/2)) ∧ ¬3 ∣ a ∧
      13∉P ∧ (∀ p ∈ P, 7 ∣ p+1 → p=41) ∧ (∀ p ∈ P, ¬41 ∣ p+1)) ∧
    (¬5 ∣ a → ¬q ∣ 2^a+1 ∧ ∃ p ∈ P, q ∣ p+1) := by
  have parity := five_low_supplier_parity prime five_absent balance low hq qm unique
  have origin := five_low_supplier_origin prime five_absent balance low hq qm unique seed5
  constructor
  · intro five
    have residue : a%20=10 := by omega
    have div41 : 41 ∣ 2^a+1 := by
      rw [Nat.add_comm (2^a) 1]
      exact (show 41 ∣ 1+2^10 by decide).trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=10) residue)
    obtain ⟨_,seed,slot,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    have h41 := seed 41 (by decide) (by decide) (by decide) div41
    have eq := unique 41 h41 (by decide)
    subst q
    have odd := parity.mp div41
    have no30 := five_binary30_incompatible prime balance
    have seven (p : ℕ) (hp : p∈P) (d : 7 ∣ p+1) : p=41 :=
      slot 7 (by decide) (by decide) (by decide) p hp 41 h41 d (by decide)
    exact ⟨rfl,div41,odd,by omega,fun h13 => (by decide : (13:ℕ)≠41) (seven 13 h13 (by decide)),
      seven,(origin.1 odd).2.2⟩
  · intro nf
    have nd : ¬5 ∣ a/2 := by omega
    have zero := padicValNat.eq_zero_of_not_dvd nd
    exact origin.2 (zero ▸ (show Even 0 by decide))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_low_binary_prime_classes {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2) (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q)
    (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1) :
    ∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r=5 ∨ r=41 ∨ r%12=1 := by
  have cases41 := five_low_forty_one prime five_absent balance low hq qm unique seed5
  intro r rp div
  by_cases r5 : r=5
  · exact Or.inl r5
  have r2 : r≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 (by omega : a≠0)
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right even).mp div)
  have mem := (facts prime (hK5 e) balance).2.1 r rp r2
    (fun h => r5 (Finset.mem_singleton.mp h)) div
  have r4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even rp r2
    (Nat.even_iff.mpr (by omega : a%2=0)) (by simpa only [Nat.add_comm 1 (2^a)] using div : r ∣ 1+2^a)
  by_cases three : r%3=2
  · have eq := unique r mem (by omega)
    by_cases five : 5 ∣ a
    · exact Or.inr (Or.inl (eq.trans (cases41.1 five).1))
    · exact ((cases41.2 five).1 (eq ▸ div)).elim
  have nz : r%3≠0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero z)
    omega
  have one : r%3=1 := by omega
  have table : ∀ i : Fin 12, i.val%3=1 → i.val%4=1 → i.val=1 := by decide
  exact Or.inr (Or.inr (table ⟨r%12,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 3∣12)).trans one)
    ((Nat.mod_mod_of_dvd r (by decide : 4∣12)).trans r4)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem low_odd_divisor_level {a d : ℕ} (low : a%4=2) (odd : Odd d) (dvd : d∣a) :
    a%(2*(2*d))=2*d := by
  obtain ⟨k,hk⟩ := dvd
  have mod4 : (d%4*(k%4))%4=2 := (Nat.mul_mod _ _ 4).symm.trans (hk ▸ low)
  have odm := Nat.odd_iff.mp odd
  have cases4 : d%4=1 ∨ d%4=3 := by omega
  have rem : k%4=2 := by rcases cases4 with o|t <;> simp only [*] at mod4 <;> omega
  have eq : a=2*d+2*(2*d)*(k/4) := by
    calc
      a = d*k := hk
      _ = d*(2+4*(k/4)) := congrArg (d*·) (by omega)
      _ = _ := by ring
  have pos := odd.pos
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 2*d<2*(2*d))]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_low_odd_divisor_sieve {a : ℕ} (low : a%4=2)
    (classes : ∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r=5 ∨ r=41 ∨ r%12=1) :
    ∀ d ∈ ({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ), ¬d∣a := by
  have witnesses : ∀ d ∈ ({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ), ∃ r : ℕ, Odd d ∧
      r.Prime ∧ r≠5 ∧ r≠41 ∧ r%12≠1 ∧ r ∣ 1+2^(2*d) := by
    intro d mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨29,by decide,by norm_num,by decide,by decide,by decide,
        ⟨565,by rfl⟩⟩
    · exact ⟨53,by decide,by norm_num,by decide,by decide,by decide,
        ⟨1266205,by rfl⟩⟩
    · exact ⟨137,by decide,by norm_num,by decide,by decide,by decide,
        ⟨125400505,by rfl⟩⟩
    · exact ⟨1013,by decide,by norm_num,by decide,by decide,by decide,
        ⟨69465690205,by rfl⟩⟩
    · exact ⟨101,by decide,by norm_num,by decide,by decide,by decide,
        ⟨11147523830125,by rfl⟩⟩
    · exact ⟨8681,by decide,by norm_num,by decide,by decide,by decide,
        ⟨531239029884505,by rfl⟩⟩
    · exact ⟨149,by decide,by norm_num,by decide,by decide,by decide,
        ⟨126774939137440139965,by rfl⟩⟩
    · exact ⟨10169,by decide,by norm_num,by decide,by decide,by decide,
        ⟨475533806515735735945,by rfl⟩⟩
    · exact ⟨173,by decide,by norm_num,by decide,by decide,by decide,
        ⟨447232673152232758272805,by rfl⟩⟩
    · exact ⟨3761,by decide,by norm_num,by decide,by decide,by decide,
        ⟨5266429308313237011003985,by rfl⟩⟩
    · exact ⟨1181,by decide,by norm_num,by decide,by decide,by decide,
        ⟨281377645170388626778960004293045,by rfl⟩⟩
    · exact ⟨1709,by decide,by norm_num,by decide,by decide,by decide,
        ⟨3111124624423442651618038760164645,by rfl⟩⟩
    · exact ⟨269,by decide,by norm_num,by decide,by decide,by decide,
        ⟨80959373542528110266379088757000615365,by rfl⟩⟩
    · exact ⟨569,by decide,by norm_num,by decide,by decide,by decide,
        ⟨9798218452781468867107081842112636865545,by rfl⟩⟩
    · exact ⟨293,by decide,by norm_num,by decide,by decide,by decide,
        ⟨304447033427039223775231648773356471071405,by rfl⟩⟩
    · exact ⟨317,by decide,by norm_num,by decide,by decide,by decide,
        ⟨1152603814929734162621202549460791024965246485,by rfl⟩⟩
    · exact ⟨761,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2062122777722299856713465644943385813437041867432337225,by rfl⟩⟩
    · exact ⟨389,by decide,by norm_num,by decide,by decide,by decide,
        ⟨64546033268757642815792179158947726643726019994488786765,by rfl⟩⟩
    · exact ⟨809,by decide,by norm_num,by decide,by decide,by decide,
        ⟨7945305534037034736919466463985970840653661279519371249945,by rfl⟩⟩
    · exact ⟨41201,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2496153851425338647962077957084401023310623324727524610065,by rfl⟩⟩
    · exact ⟨857,by decide,by norm_num,by decide,by decide,by decide,
        ⟨30721205270874325174421828379133731714963563419063334671619305,by rfl⟩⟩
    · exact ⟨5669,by decide,by norm_num,by decide,by decide,by decide,
        ⟨74307491034437951453814096090083212078952263468371219794892205,by rfl⟩⟩
    · exact ⟨3389,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2085390457100483127274473296834368268902312064769098799789443731239445,by rfl⟩⟩
    · exact ⟨509,by decide,by norm_num,by decide,by decide,by decide,
        ⟨56872342454477502663836436644738658081173862802377487249242428294652814165,by rfl⟩⟩
    · exact ⟨557,by decide,by norm_num,by decide,by decide,by decide,
        ⟨871933973171332617109273746330125182514545259897728689969395156974373557093899685,by rfl⟩⟩
    · exact ⟨653,by decide,by norm_num,by decide,by decide,by decide,
        ⟨209346355741099916191855113621518124555242097137558617575207753293448793950935674121699193819205,by rfl⟩⟩
    · exact ⟨9413,by decide,by norm_num,by decide,by decide,by decide,
        ⟨997999610230036429571647974838770647987116774209420958549789003094532678259687004552724529219066696284685,by rfl⟩⟩
    · exact ⟨3821,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2577990460376503481567589642773070780232906259517498473432890173007440576517744740343775598984880636011948965605,by rfl⟩⟩
    · exact ⟨773,by decide,by norm_num,by decide,by decide,by decide,
        ⟨203891364535029646635337853040846643234565274362046295823794532492862725855095527096580937929546782099904931385805,by rfl⟩⟩
    · exact ⟨797,by decide,by norm_num,by decide,by decide,by decide,
        ⟨809990551470172079565846666249376372123496170900007375417396284987656092226110788779688002910959169208250681296344885,by rfl⟩⟩
    · exact ⟨6689,by decide,by norm_num,by decide,by decide,by decide,
        ⟨101199179554674026809203360057640535922303243437796975414483535111525120380622337886828188292759523349369621933566141262305,by rfl⟩⟩
    · exact ⟨11597,by decide,by norm_num,by decide,by decide,by decide,
        ⟨15668679923592456897243334653100037387980541534175175913630469069169597484551994553035074819215391169284352022209756357970479469445,by rfl⟩⟩
    · exact ⟨5021,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2607759894758926006782067075743954711982985099416900848024928395216995655371180685029492206593032588847549638819008222273823745505584858038899444405,by rfl⟩⟩
  intro d mem div
  obtain ⟨r,odd,pr,n5,n41,n1,source⟩ := witnesses d mem
  have bi := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2*d) (low_odd_divisor_level low odd div)
  have dv : r ∣ 2^a+1 := by simpa only [Nat.add_comm 1 (2^a)] using source.trans bi
  rcases classes r pr dv with f|f|f
  · exact n5 f
  · exact n41 f
  · exact n1 f

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem five_low_odd_valuation_one {a : ℕ} (low : a%4=2) (five : 5∣a) (not_square : ¬25∣a) :
    padicValNat 5 (a/2)=1 := by
  have half : a/2≠0 := by omega
  have one : 5^1 ∣ a/2 := by change 5 ∣ a/2; omega
  have two : ¬5^2 ∣ a/2 := by change ¬25 ∣ a/2; omega
  have lo := (Nat.pow_dvd_iff_le_padicValNat Nat.prime_five.ne_one half).mp one
  have hi := mt (Nat.pow_dvd_iff_le_padicValNat Nat.prime_five.ne_one half (k:=2)).mpr two
  omega

end EvenFiveSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R1

-- Divisibility by 5 determines the source of 3. Every binary factor lies in the classified residue classes.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    4 ∣ n.factorization 5 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) →
    (padicValNat 2 n)%4=2 →
    (∀ r : ℕ, r.Prime → r ∣ 2^(padicValNat 2 n)+1 → r=5 ∨ r=41 ∨ r%12=1) →
    (∀ d ∈ ({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251} : Finset ℕ), ¬d ∣ (padicValNat 2 n)) →
    ((padicValNat 2 n)%36=18 → (n.factorization 5)%8=4 → ∀ p : ℕ, p≤623 → (p∈((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))) ↔ p∈({3,7,11,13,19,37,79,109,157,313} : Finset ℕ))) →
    (∃ q ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))), 3 ∣ q+1 ∧
      (5 ∣ (padicValNat 2 n) → q=41 ∧ q ∣ 2^(padicValNat 2 n)+1 ∧ padicValNat 5 ((padicValNat 2 n)/2)=1 ∧ ¬3 ∣ (padicValNat 2 n) ∧
        13∉((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))) ∧ (∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))), 7 ∣ p+1 → p=41) ∧ (∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))), ¬41 ∣ p+1)) ∧
      (¬5 ∣ (padicValNat 2 n) → ¬q ∣ 2^(padicValNat 2 n)+1 ∧ ∃ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))), q ∣ p+1)) → padicValNat 2 n ≤ A

-- Fifteen small primes, one large binary prime, and exterior suppliers of five of the small primes are required.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    4 ∣ n.factorization 5 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) →
    2^20 ∣ (padicValNat 2 n) → ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))) →
    (∃ q ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))), q.Prime ∧ q ∣ 2^(padicValNat 2 n)+1 ∧ q%3=2 ∧ 2^21 ∣ q-1 ∧ 104857601≤q ∧
      (∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))), 3 ∣ p+1 → p=q) ∧
      ∀ c ∈ ({61,103,127,199,499} : Finset ℕ), ∃ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))), p ∉ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ∧
        ∃ k : ℕ, p+1=c*k ∧ (p=q ∨ k%6=2) ∧ (c=61 → 487≤p) ∧ (c=103 → 823≤p) ∧
          (c=127 → 2539≤p) ∧ (c=199 → 397≤p) ∧ (c=499 → p=997 ∨ 12973≤p)) → padicValNat 2 n ≤ A

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 19 (max A B), ?_⟩
  intro n hn repeated emin esieve asieve evenA evenE three seven alternatives unique35 fourE seed5
  by_cases small : padicValNat 2 n ≤ 19
  · exact small.trans (le_max_left 19 _)
  have amin : 20≤padicValNat 2 n := by omega
  obtain ⟨prime,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
  have five_absent : 5∉P := fun h => (Finset.mem_filter.mp h).2 (by decide)
  by_cases four : 4 ∣ padicValNat 2 n
  · have early : ∀ r : ℕ, 2≤r → r<20 → (padicValNat 2 n)%2^(r+1) ≠ 2^r := by
      have bounded : ∀ i : Fin 20, 2≤ i.val → i.val ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ) := by decide +kernel
      exact fun r lo hi => asieve r (bounded ⟨r,hi⟩ lo)
    have dy := EvenFiveSupport.five_binary_sieve_divisor four early
    obtain ⟨core,q,hq,qp,qd,qm,order,large,unique⟩ :=
      EvenFiveSupport.five_deep_binary_mandatory prime balance amin emin four early
    have exterior := EvenFiveSupport.five_deep_exterior_suppliers prime balance dy seed5 core large unique
    exact (hB n hn repeated emin esieve asieve evenA evenE three seven alternatives unique35 fourE seed5
      dy core ⟨q,hq,qp,qd,qm,order,large,unique,exterior⟩).trans ((le_max_right A B).trans (le_max_right 19 _))
  · have evenMod := Nat.even_iff.mp evenA
    have low : (padicValNat 2 n)%4=2 := by omega
    obtain ⟨q,⟨mem,q2,q5,dv⟩,uniq⟩ := unique35 3 (by decide)
    have hq : q∈P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨q2,mem⟩,
      fun h => q5 (Finset.mem_singleton.mp h)⟩
    have unique (p : ℕ) (hp : p∈P) (d : 3 ∣ p+1) : p=q := by
      obtain ⟨er,five⟩ := Finset.mem_filter.mp hp
      exact uniq p ⟨Finset.mem_of_mem_erase er,Finset.ne_of_mem_erase er,
        fun h => five (Finset.mem_singleton.mpr h),d⟩
    have qm : q%3=2 := by omega
    have classes := EvenFiveSupport.five_low_binary_prime_classes prime five_absent balance low hq qm unique seed5
    have sieve := EvenFiveSupport.five_low_odd_divisor_sieve low classes
    have origin := EvenFiveSupport.five_low_forty_one prime five_absent balance low hq qm unique seed5
    have no25 := sieve 25 (by decide)
    refine (hA n hn repeated emin esieve asieve evenA evenE three seven alternatives unique35 fourE seed5
      low classes sieve (EvenFiveSupport.five_double_seed_clearance prime balance) ⟨q,hq,dv,?_,origin.2⟩).trans
      ((le_max_left A B).trans (le_max_right 19 _))
    intro five
    obtain ⟨eq,bin,_,three,absent,slot,noShift⟩ := origin.1 five
    exact ⟨eq,bin,EvenFiveSupport.five_low_odd_valuation_one low five no25,three,absent,slot,noShift⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R1
