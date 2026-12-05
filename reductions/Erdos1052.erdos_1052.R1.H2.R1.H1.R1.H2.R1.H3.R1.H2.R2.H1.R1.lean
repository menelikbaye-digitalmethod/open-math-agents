import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2

/-!
# The fifteen-prime support in the odd binary exponent branch

Credit: @manolosake. The parent is due to @Rexarrior and the forest
inequalities to @adammcarter. The parent-window method builds on
@MacChan1203's note 222744. The example in @AlfredMelson's note 232103
inspired testing which primes are compulsory. All rational certificates
below are checked by the kernel.
-/

namespace OddFiveSupport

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
theorem five_odd_mandatory_primes {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (a_min : 20≤a) (e_min : 41≤e) :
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

  have abundance_eq_one_add_inv {p : ℕ} (pos : 0<p) :
      abundance p = 1+1/(p:ℚ) := by
    unfold abundance
    rw [add_div,div_self (by exact_mod_cast pos.ne')]

  have five_seeded_weighted_leaf_bound {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (checked : seededProfileOK seeded allowed rows = true) {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*5^e*(∏ p ∈ P, p))
      (permitted : ∀ p ∈ P, allowed p = true)
      (noShift : ∀ p ∈ P, ∀ r ∈ seeded, ¬r ∣ 1+p) :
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
      · rw [← abundance_eq_one_add_inv (prime p hp).1.pos]
        exact le_mul_of_one_le_right apos bounds.1
      · change abundance p*profileWeight rows p ≤ terminalFactor p
        rw [← charge_eq p2]
        exact mul_le_mul_of_nonneg_left bounds.2 apos
    have h4 (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (div : r ∣ p+1) :
        (1+1/(r:ℚ))*β p ≤ β r := by
      have step := seededProfile_child checked (prime p hp).1 (prime p hp).2
        (prime r hr).1 (prime r hr).2 (by simpa [Nat.add_comm] using div)
        (permitted p hp) (fun h => noShift p hp r h (by simpa [Nat.add_comm] using div))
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

  have five_filtered_seeded_profile_balance_impossible {seeded : Finset ℕ} {allowed keep : ℕ → Bool} {rows : List (ℕ × ℕ × ℚ)}
      (checked : seededProfileOK seeded allowed rows = true)
      (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight rows 3)*
        fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss)) < 2)
      {a e : ℕ} {P : Finset ℕ} (a_min : 20≤a) (e_min : 41≤e)
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*5^e*(∏ p ∈ P, p))
      (permitted : ∀ p ∈ P, allowed p = true)
      (kept : ∀ p ∈ P, keep p = true)
      (noShift : ∀ p ∈ P, ∀ r ∈ seeded, ¬r ∣ 1+p) : False := by
    obtain ⟨L,sub,leaves,lower⟩ := five_seeded_weighted_leaf_bound checked prime balance permitted noShift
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

  let oddCoreGate (m p : ℕ) : Bool :=
    decide (p=3 ∨ p%3=1) && permittedParent 1 ∅ p &&
      decide (p≤37 ∨ ¬37 ∣ p) && decide (p≤41 ∨ ¬41 ∣ p) && decide (p≤43 ∨ ¬43 ∣ p) &&
      decide (p≠m) && decide (¬m ∣ p+1) && decide (m=13 ∨ p=13 ∨ ¬7 ∣ p+1)

  let oddMissingRows (m : ℕ) : List (ℕ × ℕ × ℚ) :=
    match m with
    | 13 => [
        ⟨3, 0, 1⟩, ⟨7, 6, 49/48⟩]
    | 37 => [
        ⟨3, 0, 1⟩, ⟨7, 1, 56/51⟩, ⟨13, 3, 52/51⟩,
        ⟨19, 3, 76/75⟩, ⟨31, 1, 248/243⟩, ⟨61, 3, 244/243⟩]
    | 61 => [
        ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 9, 310/309⟩, ⟨37, 1, 740/729⟩,
        ⟨73, 9, 730/729⟩, ⟨103, 3, 412/411⟩, ⟨127, 9, 1270/1269⟩]
    | 73 => [
        ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 380/369⟩, ⟨31, 1, 248/243⟩, ⟨37, 9, 370/369⟩,
        ⟨61, 3, 244/243⟩, ⟨79, 1, 1264/1251⟩, ⟨103, 3, 412/411⟩,
        ⟨127, 9, 1270/1269⟩, ⟨157, 1, 1256/1251⟩, ⟨313, 3, 1252/1251⟩]
    | 103 => [
        ⟨3, 0, 1⟩, ⟨7, 1, 2366/2187⟩, ⟨13, 16, 2197/2187⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 1, 1264/1251⟩,
        ⟨127, 9, 1270/1269⟩, ⟨157, 1, 1256/1251⟩, ⟨199, 1, 2587/2580⟩,
        ⟨313, 3, 1252/1251⟩, ⟨337, 1, 4381/4374⟩, ⟨397, 12, 5161/5160⟩,
        ⟨487, 9, 4870/4869⟩, ⟨673, 12, 8749/8748⟩]
    | 127 => [
        ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 1, 1264/1251⟩,
        ⟨103, 3, 412/411⟩, ⟨157, 1, 1256/1251⟩, ⟨199, 1, 2587/2580⟩,
        ⟨313, 3, 1252/1251⟩, ⟨397, 12, 5161/5160⟩, ⟨487, 9, 4870/4869⟩]
    | 157 => [
        ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 3, 316/315⟩,
        ⟨103, 3, 412/411⟩, ⟨127, 9, 1270/1269⟩, ⟨199, 1, 2587/2580⟩,
        ⟨397, 12, 5161/5160⟩, ⟨487, 9, 4870/4869⟩]
    | 199 => [
        ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
        ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 1, 1264/1251⟩,
        ⟨103, 3, 412/411⟩, ⟨127, 9, 1270/1269⟩, ⟨157, 1, 1256/1251⟩,
        ⟨313, 3, 1252/1251⟩, ⟨487, 9, 4870/4869⟩]
    | 313 => [
        ⟨3, 0, 1⟩, ⟨7, 1, 8960/8229⟩, ⟨13, 7, 640/633⟩,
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
        ⟨3, 0, 1⟩, ⟨7, 1, 8960/8229⟩, ⟨13, 7, 640/633⟩,
        ⟨19, 1, 30400/29169⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 29600/29169⟩,
        ⟨61, 7, 4880/4869⟩, ⟨73, 12, 29200/29169⟩, ⟨79, 1, 10112/10011⟩,
        ⟨103, 7, 8240/8229⟩, ⟨127, 12, 17780/17769⟩, ⟨157, 1, 10048/10011⟩,
        ⟨199, 1, 2587/2580⟩, ⟨313, 6, 10016/10011⟩, ⟨397, 12, 5161/5160⟩,
        ⟨487, 9, 4870/4869⟩, ⟨823, 9, 8230/8229⟩, ⟨1249, 3, 4996/4995⟩,
        ⟨1459, 1, 29180/29169⟩, ⟨1999, 3, 7996/7995⟩, ⟨2503, 3, 10012/10011⟩,
        ⟨2539, 1, 17773/17769⟩, ⟨2917, 9, 29170/29169⟩, ⟨5077, 6, 35539/35538⟩]
    | _ => []

  let testedPrimes : List ℕ := [13, 37, 61, 73, 103, 127, 157, 199, 313, 499]

  have odd_missing_certificates (m : ℕ) (hm : m ∈ testedPrimes) :
      seededProfileOK {3} (oddCoreGate m) (oddMissingRows m) = true ∧
      (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
        ((abundance 3*profileWeight (oddMissingRows m) 3)*
        fiveFilteredRootRectangle (fun p => decide (p≠m)) (oddMissingRows m)/(1-fiveRootTailLoss)) < 2 := by
    simp only [testedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

  have odd_core_member {a e : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
      (odd : Odd a) (a_min : 20≤a) (e_min : 41≤e)
      {m : ℕ} (hm : m ∈ testedPrimes) (given13 : m=13 ∨ 13 ∈ P) : m ∈ P := by
    by_contra absent
    have specs : m.Prime ∧ m≠2 ∧ m ∉ ({5} : Finset ℕ) := by
      simp only [testedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    obtain ⟨close, _, unique, noShift, _, _, _, _⟩ := facts prime (hK5 e) balance
    have blocked3 := noShift 3 (by decide) (by decide) (by decide)
      (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
    obtain ⟨checked,gap⟩ := odd_missing_certificates m hm
    apply five_filtered_seeded_profile_balance_impossible (seeded := {3}) (allowed := oddCoreGate m)
      (rows := oddMissingRows m) (keep := fun p => decide (p≠m)) (a := a) (e := e) (P := P)
      checked gap a_min e_min prime balance _
      (fun p hp => decide_eq_true (fun eq => absent (eq ▸ hp))) _
    · intro p hp
      have pp := (prime p hp).1
      have gate (d : ℕ) (hd : 2≤d) : p≤d ∨ ¬d ∣ p := by
        by_cases le : p≤d
        · exact Or.inl le
        · refine Or.inr fun div => ?_
          rcases (Nat.dvd_prime pp).mp div with one | eq <;> omega
      have mod3 : p=3 ∨ p%3=1 := by
        by_cases eq : p=3
        · exact Or.inl eq
        have nzero : p%3 ≠ 0 := fun z => eq
          (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)).symm)
        have no3 := blocked3 p hp
        exact Or.inr (by omega)
      have seven : m=13 ∨ p=13 ∨ ¬7 ∣ p+1 := by
        rcases given13 with eq | h13
        · exact Or.inl eq
        · refine Or.inr (or_iff_not_imp_left.mpr fun ne div => ne ?_)
          exact unique 7 (by decide) (by decide) (by decide) p hp 13 h13 div (by decide)
      simp only [oddCoreGate, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨mod3, permittedParent_of_prime pp pp.not_dvd_one (by simp)⟩,
        gate 37 (by decide)⟩,gate 41 (by decide)⟩,gate 43 (by decide)⟩,
        fun eq => absent (eq ▸ hp)⟩,fun div => absent (close m specs.1 specs.2.1 specs.2.2 p hp div)⟩,seven⟩
    · intro p hp r hr
      have eq := Finset.mem_singleton.mp hr
      subst r
      simpa only [Nat.add_comm 1 p] using blocked3 p hp
  have h13 : 13 ∈ P := odd_core_member prime balance odd a_min e_min (by decide) (Or.inl rfl)
  have forced (m : ℕ) (hm : m ∈ testedPrimes) : m ∈ P :=
    odd_core_member prime balance odd a_min e_min hm (Or.inr h13)
  obtain ⟨close, seed, _, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have h3 := seed 3 (by decide) (by decide) (by decide) (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have h7 := close 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h19 := close 19 (by decide) (by decide) (by decide) 37 (forced 37 (by decide)) (by decide)
  have h31 := close 31 (by decide) (by decide) (by decide) 61 (forced 61 (by decide)) (by decide)
  have h79 := close 79 (by decide) (by decide) (by decide) 157 (forced 157 (by decide)) (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | assumption | exact forced _ (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem exp_cycle {q d : ℕ} {x : ZMod q} (period : x^d=1) (j : ℕ) :
    x^j=x^(j%d) := by
  calc
    x^j = x^(j%d+d*(j/d)) := congrArg (fun i : ℕ => x^i) (Nat.mod_add_div j d).symm
    _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem odd_source {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (mem : q ∈ P) (large : 4<q) (q6 : q%6=1)
    (no2 : ¬q ∣ 2^a+1) (no5 : ¬q ∣ 1+5^e) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=2 := by
  have qp := (prime q mem).1
  have rhs : q ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) :=
    (Finset.dvd_prod_of_mem (fun p => p) mem).mul_left _
  rw [← balance] at rhs
  rcases qp.dvd_mul.mp rhs with seeds | shifts
  · rcases qp.dvd_mul.mp seeds with d | d
    · exact (no2 d).elim
    · exact (no5 d).elim
  obtain ⟨p,hp,div⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp shifts
  obtain ⟨pp,p2⟩ := prime p hp
  have p3 : p≠3 := by
    intro eq
    subst p
    have bound := Nat.le_of_dvd (by decide : 0<3+1) div
    omega
  have p0 : p%3≠0 := fun z => p3
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)).symm)
  have no3 := (facts prime (hK5 e) balance).2.2.2.1 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd)) p hp
  have par := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have p6 : p%6=1 := by
    have one : p%3=1 := by omega
    have table : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
    exact table ⟨p%6,Nat.mod_lt _ (by decide)⟩
      ((Nat.mod_mod_of_dvd p (by decide : 2∣6)).trans par)
      ((Nat.mod_mod_of_dvd p (by decide : 3∣6)).trans one)
  obtain ⟨k,eq⟩ := div
  have mul6 : (p+1)%6=(q%6*(k%6))%6 := by rw [eq,Nat.mul_mod]
  rw [q6] at mul6
  exact ⟨p,hp,k,eq,by omega⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem five_odd_499_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (even_e : Even e) (a_sieve : ∀ d, d ∣ a → d%6=1) (mem : 499 ∈ P) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ (p=997 ∨ 12973≤p) := by
  have no2 : ¬499 ∣ 2^a+1 := by
    intro div
    have zero := (ZMod.natCast_eq_zero_iff (2^a+1) 499).mpr div
    push_cast at zero
    rw [exp_cycle (show (2:ZMod 499)^166=1 by decide +kernel) a] at zero
    have tab : ∀ i : Fin 166, (2:ZMod 499)^i.val+1=0 → i.val=83 := by decide +kernel
    have residue := tab ⟨a%166,Nat.mod_lt _ (by decide)⟩ zero
    have contradiction := a_sieve 83 (by change a%166=83 at residue; omega)
    norm_num at contradiction
  have no5 : ¬499 ∣ 1+5^e := by
    intro div
    have impossible := mod_four_of_dvd_one_add_pow_even (by decide : Nat.Prime 499)
      (by decide) even_e div
    norm_num at impossible
  obtain ⟨p,hp,k,eq,mod6⟩ := odd_source prime balance odd mem (by decide) (by decide) no2 no5
  refine ⟨p,hp,k,eq,mod6,?_⟩
  have repr : 499*k-1=p := by omega
  by_cases lt : k<26
  · have cert : ∀ i : Fin 26, i.val%6=2 → (499*i.val-1).Prime → i.val=2 := by
      decide +kernel
    have result := cert ⟨k,lt⟩ mod6 (repr.symm ▸ (prime p hp).1)
    exact Or.inl (by change k=2 at result; omega)
  · exact Or.inr (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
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
set_option maxHeartbeats 3000000 in
theorem five_odd_exponent_levels {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_e : Even e) (mem : 103 ∈ P)
    (sieve : ∀ d, 3≤d → d≤283 → d≠4 → e%(2*d)≠d) : e%8=4 ∨ 512 ∣ e := by
  have not2 : e%4≠2 := by
    intro terminal
    have d13 : 13 ∣ 1+5^e := (show 13 ∣ 1+5^2 by decide).trans
      (one_add_pow_dvd_of_odd_mul (e0:=2) terminal)
    exact (facts prime (hK5 e) balance).2.2.2.2.2.2.2 13 (by decide) (by decide)
      (by decide) d13 103 mem (by decide)
  have start := double_divisor (d:=2) (by decide) (even_iff_two_dvd.mp even_e) not2
  by_cases four : e%8=4
  · exact Or.inl four
  have h8 := double_divisor (d:=4) (by decide) start four
  have lift (d : ℕ) (h : 8≤d ∧ d≤256) (hd : d ∣ e) : 2*d ∣ e :=
    double_divisor (by omega) hd (sieve d (by omega) (by omega) (by omega))
  have h16 := lift 8 (by decide) h8
  have h32 := lift 16 (by decide) h16
  have h64 := lift 32 (by decide) h32
  have h128 := lift 64 (by decide) h64
  have h256 := lift 128 (by decide) h128
  exact Or.inr (lift 256 (by decide) h256)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem five_odd_313_sources {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (mem : 313 ∈ P) :
    (e%8=4 → ∀ p ∈ P, ¬313 ∣ p+1) ∧
    (512 ∣ e → ∃ p ∈ P, ∃ k : ℕ, p+1=313*k ∧ k%6=2 ∧ 2503≤p) := by
  constructor
  · intro four
    have seed : 313 ∣ 1+5^e := (show 313 ∣ 1+5^4 by decide).trans
      (one_add_pow_dvd_of_odd_mul (e0:=4) four)
    exact (facts prime (hK5 e) balance).2.2.2.2.2.2.2 313 (by decide) (by decide) (by decide) seed
  · intro deep
    have no5 : ¬313 ∣ 1+5^e := by
      intro div
      have zero := (ZMod.natCast_eq_zero_iff (1+5^e) 313).mpr div
      push_cast at zero
      have zero8 : e%8=0 := by omega
      rw [exp_cycle (show (5:ZMod 313)^8=1 by decide) e,zero8,pow_zero] at zero
      exact (by decide : (1:ZMod 313)+1≠0) zero
    have no2 : ¬313 ∣ 2^a+1 := by
      intro div
      have zero := (ZMod.natCast_eq_zero_iff (2^a+1) 313).mpr div
      push_cast at zero
      rw [exp_cycle (show (2:ZMod 313)^156=1 by decide +kernel) a] at zero
      have tab : ∀ i : Fin 156, (2:ZMod 313)^i.val+1=0 → i.val=78 := by decide +kernel
      have residue := tab ⟨a%156,Nat.mod_lt _ (by decide)⟩ zero
      have par := Nat.odd_iff.mp odd
      change a%156=78 at residue
      omega
    obtain ⟨p,hp,k,eq,mod6⟩ := odd_source prime balance odd mem (by decide) (by decide) no2 no5
    refine ⟨p,hp,k,eq,mod6,?_⟩
    have cannot : k≠2 := by
      intro two
      have value : p=625 := by omega
      have bad := value ▸ (prime p hp).1
      exact (by decide : ¬ Nat.Prime 625) bad
    omega

end OddFiveSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1

-- The five-power seed supplies 313, so no shifted simple prime supplies it.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    3 ∣ n → Odd (padicValNat 2 n) → (∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))), p % 3 ≠ 2) →
    ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ n.primeFactors →
    (∃ p ∈ n.primeFactors, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ (p=997 ∨ 12973≤p)) →
    n.factorization 5 % 8 = 4 →
    (∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))), ¬313 ∣ p+1) → padicValNat 2 n ≤ A

-- Here 313 instead requires a simple supplier of size at least 2503.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    3 ∣ n → Odd (padicValNat 2 n) → (∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))), p % 3 ≠ 2) →
    ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ n.primeFactors →
    (∃ p ∈ n.primeFactors, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ (p=997 ∨ 12973≤p)) →
    512 ∣ n.factorization 5 →
    (∃ p ∈ n.primeFactors, ∃ k : ℕ, p+1=313*k ∧ k%6=2 ∧ 2503≤p) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 19 (max A B), ?_⟩
  intro n hn repeated emin even_e sieve adiv a14 dyadic three odd supportmod
  by_cases small : padicValNat 2 n ≤ 19
  · exact small.trans (le_max_left 19 _)
  obtain ⟨prime,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
  have sub {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have mandatory : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P :=
    OddFiveSupport.five_odd_mandatory_primes prime balance odd (by omega) (by omega)
  have allPrimes : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ n.primeFactors := fun _ h => sub (mandatory h)
  obtain ⟨p,hp,k,eq499,k6,gap499⟩ := OddFiveSupport.five_odd_499_supplier prime balance odd
    even_e (adiv odd) (mandatory (by decide))
  have witness := And.intro eq499 (And.intro k6 gap499)
  have sources := OddFiveSupport.five_odd_313_sources prime balance odd (mandatory (by decide))
  rcases OddFiveSupport.five_odd_exponent_levels prime balance even_e (mandatory (by decide)) sieve with four | deep
  · exact (hA n hn repeated emin even_e sieve adiv a14 dyadic three odd supportmod allPrimes
      ⟨p,sub hp,k,witness⟩ four (sources.1 four)).trans ((le_max_left A B).trans (le_max_right 19 _))
  · obtain ⟨q,hq,j,eq313,j6,lo⟩ := sources.2 deep
    exact (hB n hn repeated emin even_e sieve adiv a14 dyadic three odd supportmod allPrimes
      ⟨p,sub hp,k,witness⟩ deep ⟨q,sub hq,j,eq313,j6,lo⟩).trans ((le_max_right A B).trans (le_max_right 19 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1
