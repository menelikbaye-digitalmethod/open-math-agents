import OMAStatements.S_oeis_a387523

/-!
# Proof of OEIS A387523 conjecture on A386482

We prove by induction on `k` that `hist k` satisfies a structural invariant tracking:
1. the current term `x = (hist k).headD 0` satisfies `2 ≤ x`;
2. every odd prime `p > 2` dividing some term of `hist k` already has `2 * p ∈ hist k`;
3. the used even numbers form `[2, B] ∪ [x, E]` when `x` is even (with `B ≤ x ≤ E ≤ 2 * B`),
   and `[2, B]` (with `B = E` and `2 * x ≤ 3 * B`) when `x` is odd.

From this invariant, every even step `x'` satisfies `x' ≤ 2 * B` (forcing any new odd prime
divisor `p` of `x'` to satisfy `x' = 2 * p`), and every odd step `x'` satisfies `2 * x' ≤ 3 * B`
(which forbids any new odd prime divisor of `x'`).
-/

namespace OMAProofA387523

open OMA.S_oeis_a387523

private def downSet (used : List ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun k => 0 < k ∧ k ∉ used ∧ 1 < Nat.gcd k x)

private def upSet (used : List ℕ) (x : ℕ) : Set ℕ :=
  {k | x < k ∧ k ∉ used ∧ 1 < Nat.gcd k x}

private lemma hist_ne_nil (k : ℕ) : hist k ≠ [] := by
  cases k <;> simp [hist]

private lemma hist_headD_eq (k : ℕ) : (hist k).headD 1 = (hist k).headD 0 := by
  cases h : hist k with
  | nil => exact absurd h (hist_ne_nil k)
  | cons a t => rfl

private lemma headD_mem_hist (k : ℕ) : (hist k).headD 0 ∈ hist k := by
  cases h : hist k with
  | nil => exact absurd h (hist_ne_nil k)
  | cons a t => simp

private lemma a_add_two (k : ℕ) : a (k + 2) = (hist k).headD 0 := by
  simp [a]

private lemma hist_succ_eq (k : ℕ) :
    hist (k + 1) = step (hist k) ((hist k).headD 0) :: hist k := by
  rw [hist, hist_headD_eq]

private lemma mem_hist_iff (k y : ℕ) :
    y ∈ hist k ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ k + 2 ∧ a m = y := by
  induction k with
  | zero =>
    constructor
    · intro hy
      simp only [hist, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨2, by omega, by omega, by simp [a, hist]⟩
      · exact ⟨1, by omega, by omega, by simp [a]⟩
    · rintro ⟨m, hm1, hm2, rfl⟩
      have hm : m = 1 ∨ m = 2 := by omega
      rcases hm with rfl | rfl <;> simp [a, hist]
  | succ k ih =>
    rw [hist_succ_eq, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨m, hm1, hm2, rfl⟩)
      · refine ⟨k + 3, by omega, by omega, ?_⟩
        rw [a_add_two (k + 1), hist_succ_eq]
        rfl
      · exact ⟨m, hm1, by omega, rfl⟩
    · rintro ⟨m, hm1, hm2, rfl⟩
      by_cases htop : m = k + 3
      · left
        subst htop
        rw [a_add_two (k + 1), hist_succ_eq]
        rfl
      · right
        exact ⟨m, hm1, by omega, rfl⟩

private lemma list_le_foldr_max (l : List ℕ) {y : ℕ} (hy : y ∈ l) :
    y ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hy
  | cons hd tl ih =>
    simp only [List.mem_cons] at hy
    simp only [List.foldr_cons]
    rcases hy with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private lemma upSet_nonempty (used : List ℕ) {x : ℕ} (hx : 2 ≤ x) :
    (upSet used x).Nonempty := by
  let M := used.foldr max 0 + 1
  refine ⟨x * (M + 1), ?_, ?_, ?_⟩
  · dsimp [M]; nlinarith
  · intro hmem
    have hle := list_le_foldr_max used hmem
    dsimp [M] at hle
    nlinarith
  · rw [Nat.gcd_comm, Nat.gcd_eq_left ⟨M + 1, rfl⟩]
    omega

private lemma step_of_down_nonempty {used : List ℕ} {x : ℕ}
    (hS : (downSet used x).Nonempty) :
    step used x ∈ downSet used x ∧
      ∀ k ∈ downSet used x, k ≤ step used x := by
  have hne : downSet used x ≠ ∅ := hS.ne_empty
  have hstep : step used x = (downSet used x).sup id := by
    unfold step
    change (if downSet used x = ∅ then _ else (downSet used x).sup id) = _
    rw [if_neg hne]
  rw [hstep]
  obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup (downSet used x) hS id
  refine ⟨?_, fun k hk => Finset.le_sup (f := id) hk⟩
  simpa [hbeq] using hb

private lemma step_of_down_empty {used : List ℕ} {x : ℕ} (hx : 2 ≤ x)
    (hS : downSet used x = ∅) :
    step used x ∈ upSet used x ∧
      ∀ k ∈ upSet used x, step used x ≤ k := by
  have hstep : step used x = sInf (upSet used x) := by
    unfold step
    change (if downSet used x = ∅ then sInf (upSet used x) else _) = _
    rw [if_pos hS]
  rw [hstep]
  exact ⟨Nat.sInf_mem (upSet_nonempty used hx), fun _ hk => Nat.sInf_le hk⟩

private lemma two_le_of_one_lt_gcd {k x : ℕ} (hg : 1 < Nat.gcd k x) (hk : 0 < k) :
    2 ≤ k := by
  by_contra h
  have hk1 : k = 1 := by omega
  subst hk1
  simp at hg

private lemma new_prime_of_even_le {H : List ℕ} {B x' p : ℕ}
    (hB : Even B)
    (hEv : ∀ e : ℕ, Even e → 2 ≤ e → e ≤ B → e ∈ H)
    (hx'2 : 2 ≤ x') (hx'Ev : Even x') (hx'le : x' ≤ 2 * B)
    (hp : p.Prime) (hp2 : 2 < p) (hpx' : p ∣ x') (hnew : ∀ y ∈ H, ¬ p ∣ y) :
    x' = 2 * p := by
  have h2pNot : 2 * p ∉ H := fun h => hnew (2 * p) h (dvd_mul_left p 2)
  have hB2p : B + 2 ≤ 2 * p := by
    rcases hB with ⟨b, rfl⟩
    by_contra hlt
    have hle : 2 * p ≤ b + b := by omega
    exact h2pNot (hEv (2 * p) ⟨p, by ring⟩ (by omega) hle)
  have h2dvd : 2 ∣ x' := even_iff_two_dvd.mp hx'Ev
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h2pdvd : 2 * p ∣ x' := hcop.mul_dvd_of_dvd_of_dvd h2dvd hpx'
  rcases h2pdvd with ⟨t, rfl⟩
  have ht0 : t ≠ 0 := by
    intro ht
    subst ht
    omega
  have ht2 : ¬ 2 ≤ t := by
    intro ht
    have : 2 * (2 * p) ≤ 2 * p * t := by nlinarith
    omega
  have ht1 : t = 1 := by omega
  subst ht1
  omega

private lemma no_new_prime_of_odd_le {H : List ℕ} {B x x' p : ℕ}
    (hB : Even B)
    (hEv : ∀ e : ℕ, Even e → 2 ≤ e → e ≤ B → e ∈ H)
    (hxH : x ∈ H) (hgcd : 1 < Nat.gcd x' x)
    (hx'Odd : Odd x') (hx'le : 2 * x' ≤ 3 * B)
    (hp : p.Prime) (hp2 : 2 < p) (hpx' : p ∣ x') (hnew : ∀ y ∈ H, ¬ p ∣ y) :
    False := by
  have h2pNot : 2 * p ∉ H := fun h => hnew (2 * p) h (dvd_mul_left p 2)
  have hB2p : B + 2 ≤ 2 * p := by
    rcases hB with ⟨b, rfl⟩
    by_contra hlt
    have hle : 2 * p ≤ b + b := by omega
    exact h2pNot (hEv (2 * p) ⟨p, by ring⟩ (by omega) hle)
  have hpnx : ¬ p ∣ x := hnew x hxH
  rcases hpx' with ⟨t, rfl⟩
  have ht0 : t ≠ 0 := by
    intro ht
    subst ht
    rcases hx'Odd with ⟨m, hm⟩
    omega
  have ht1 : t ≠ 1 := by
    intro ht
    subst ht
    rw [mul_one] at hgcd
    have hcop : Nat.Coprime p x := hp.coprime_iff_not_dvd.mpr hpnx
    rw [hcop.gcd_eq_one] at hgcd
    omega
  have htOdd : Odd t := by
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | hodd
    · exact absurd ⟨p * s, by ring⟩ (Nat.not_even_iff_odd.mpr hx'Odd)
    · exact hodd
  have ht3 : 3 ≤ t := by
    rcases htOdd with ⟨s, rfl⟩
    omega
  have h3p : 3 * p ≤ p * t := by nlinarith
  omega

private def Inv (k : ℕ) : Prop :=
  let H := hist k
  let x := H.headD 0
  2 ≤ x ∧
  (∀ p : ℕ, p.Prime → 2 < p → (∃ y ∈ H, p ∣ y) → 2 * p ∈ H) ∧
  ∃ B E : ℕ,
    Even B ∧ Even E ∧ 2 ≤ B ∧ B ≤ E ∧ E ≤ 2 * B ∧
    (∀ e : ℕ, Even e → 2 ≤ e → e ≤ B → e ∈ H) ∧
    (∀ e : ℕ, Even e → E < e → e ∉ H) ∧
    (Odd x → B = E ∧ 2 * x ≤ 3 * B) ∧
    (Even x → B ≤ x ∧ x ≤ E ∧
      (∀ e : ℕ, Even e → x ≤ e → e ≤ E → e ∈ H) ∧
      (∀ e : ℕ, Even e → B < e → e < x → e ∉ H))

private lemma inv_zero : Inv 0 := by
  refine ⟨by simp [hist], ?_, 2, 2, ⟨1, rfl⟩, ⟨1, rfl⟩, le_rfl, le_rfl, by omega, ?_, ?_, ?_, ?_⟩
  · intro p hp hp2 ⟨y, hy, hpy⟩
    simp only [hist, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · have := Nat.le_of_dvd (by omega) hpy
      omega
    · have := Nat.le_of_dvd (by omega) hpy
      omega
  · intro e he he2 heB
    have : e = 2 := by omega
    subst this
    simp [hist]
  · intro e he hgt
    simp only [hist, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · intro hodd
    simp only [hist, List.headD_cons] at hodd
    rcases hodd with ⟨m, hm⟩
    omega
  · intro _
    refine ⟨by simp [hist], by simp [hist], ?_, ?_⟩
    · intro e _ h1 h2
      simp only [hist, List.headD_cons] at h1
      have : e = 2 := by omega
      subst this
      simp [hist]
    · intro e _ h1 h2
      simp only [hist, List.headD_cons] at h2
      omega

private lemma preserve_prime_2p {H : List ℕ} {x' : ℕ}
    (hP : ∀ p : ℕ, p.Prime → 2 < p → (∃ y ∈ H, p ∣ y) → 2 * p ∈ H)
    (hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p) :
    ∀ p : ℕ, p.Prime → 2 < p → (∃ y ∈ x' :: H, p ∣ y) → 2 * p ∈ x' :: H := by
  intro p hp hp2 ⟨y, hy, hpy⟩
  by_cases hex : ∃ z ∈ H, p ∣ z
  · exact List.mem_cons_of_mem x' (hP p hp hp2 hex)
  · simp only [List.mem_cons] at hy
    rcases hy with rfl | hyH
    · have hnone : ∀ z ∈ H, ¬ p ∣ z := fun z hz hdz => hex ⟨z, hz, hdz⟩
      rw [← hnew p hp hp2 hpy hnone]
      exact List.mem_cons_self
    · exact absurd ⟨y, hyH, hpy⟩ hex

private lemma inv_step (k : ℕ) (hk : Inv k) :
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ (hist (k + 1)).headD 0 →
      (∀ y ∈ hist k, ¬ p ∣ y) → (hist (k + 1)).headD 0 = 2 * p) ∧
    Inv (k + 1) := by
  rcases hk with ⟨hx2, hP, B, E, hBEv, hEEv, hB2, hBE, hE2B, hInB, hOutE, hOddCase, hEvCase⟩
  set H := hist k
  set x := H.headD 0
  set x' := step H x
  have hH1 : hist (k + 1) = x' :: H := hist_succ_eq k
  have hhd1 : (hist (k + 1)).headD 0 = x' := by rw [hH1]; rfl
  have hxH : x ∈ H := headD_mem_hist k
  suffices hgoal :
      (∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p) ∧
      2 ≤ x' ∧
      ∃ B' E' : ℕ,
        Even B' ∧ Even E' ∧ 2 ≤ B' ∧ B' ≤ E' ∧ E' ≤ 2 * B' ∧
        (∀ e : ℕ, Even e → 2 ≤ e → e ≤ B' → e ∈ x' :: H) ∧
        (∀ e : ℕ, Even e → E' < e → e ∉ x' :: H) ∧
        (Odd x' → B' = E' ∧ 2 * x' ≤ 3 * B') ∧
        (Even x' → B' ≤ x' ∧ x' ≤ E' ∧
          (∀ e : ℕ, Even e → x' ≤ e → e ≤ E' → e ∈ x' :: H) ∧
          (∀ e : ℕ, Even e → B' < e → e < x' → e ∉ x' :: H)) by
    rcases hgoal with ⟨hnew, hx'2, hBE'⟩
    refine ⟨?_, ?_⟩
    · rw [hhd1]; exact hnew
    · unfold Inv
      rw [hH1]
      exact ⟨hx'2, preserve_prime_2p hP hnew, hBE'⟩
  rcases Nat.even_or_odd x with hxEv | hxOdd
  · -- Case 1: x is even
    rcases hEvCase hxEv with ⟨hBx, hxE, hInxE, hOutBx⟩
    by_cases hgap : B + 2 < x
    · -- Subcase 1a: x - 2 > B, so x' = x - 2
      have hx2Ev : Even (x - 2) := by
        rcases hxEv with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩
      have hx2mem : x - 2 ∈ downSet H x := by
        simp only [downSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, hOutBx (x - 2) hx2Ev (by omega) (by omega), ?_⟩
        have h2d : 2 ∣ Nat.gcd (x - 2) x :=
          Nat.dvd_gcd (even_iff_two_dvd.mp hx2Ev) (even_iff_two_dvd.mp hxEv)
        have hpos : 0 < Nat.gcd (x - 2) x := Nat.gcd_pos_of_pos_left x (by omega)
        have := Nat.le_of_dvd hpos h2d
        omega
      obtain ⟨hmem, hmax⟩ := step_of_down_nonempty ⟨x - 2, hx2mem⟩
      have hge : x - 2 ≤ x' := hmax (x - 2) hx2mem
      simp only [downSet, Finset.mem_filter, Finset.mem_range] at hmem
      have hx'eq : x' = x - 2 := by
        change x' < x ∧ 0 < x' ∧ x' ∉ H ∧ 1 < x'.gcd x at hmem
        by_contra hne
        have h1 : x' = x - 1 := by omega
        rw [h1] at hmem
        have hcop : Nat.gcd (x - 1) x = 1 := by
          have : x = (x - 1) + 1 := by omega
          conv_lhs => rw [this]
          simp
        omega
      have hx'Ev : Even x' := hx'eq ▸ hx2Ev
      have hx'2 : 2 ≤ x' := by omega
      have hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p :=
        fun p hp hp2 hpx' hnone =>
          new_prime_of_even_le hBEv hInB hx'2 hx'Ev (by omega) hp hp2 hpx' hnone
      refine ⟨hnew, hx'2, B, E, hBEv, hEEv, hB2, hBE, hE2B, ?_, ?_, ?_, ?_⟩
      · intro e he he2 heB
        exact List.mem_cons_of_mem x' (hInB e he he2 heB)
      · intro e he hgt
        simp only [List.mem_cons, not_or]
        exact ⟨by omega, hOutE e he hgt⟩
      · intro hodd
        rcases hx'Ev with ⟨m, hm⟩
        rcases hodd with ⟨r, hr⟩
        omega
      · intro _
        refine ⟨by omega, by omega, ?_, ?_⟩
        · intro e he h1 h2
          by_cases heq : e = x'
          · subst heq; exact List.mem_cons_self
          · have hge_x : x ≤ e := by
              rcases he with ⟨a, ha⟩
              rcases hxEv with ⟨b, hb⟩
              omega
            exact List.mem_cons_of_mem x' (hInxE e he hge_x h2)
        · intro e he h1 h2
          simp only [List.mem_cons, not_or]
          exact ⟨by omega, hOutBx e he h1 (by omega)⟩
    · -- Subcase 1b: x ≤ B + 2, so ALL evens in [2, E] are already in H!
      have hAllE : ∀ e : ℕ, Even e → 2 ≤ e → e ≤ E → e ∈ H := by
        intro e he he2 heE
        by_cases hleB : e ≤ B
        · exact hInB e he he2 hleB
        · have hxe : x ≤ e := by
            rcases he with ⟨a, ha⟩
            rcases hBEv with ⟨b, hb⟩
            rcases hxEv with ⟨c, hc⟩
            omega
          exact hInxE e he hxe heE
      by_cases hdown : (downSet H x).Nonempty
      · -- Downward step: x' < x ≤ E, x' ∉ H, so x' is odd!
        obtain ⟨hmem, _⟩ := step_of_down_nonempty hdown
        simp only [downSet, Finset.mem_filter, Finset.mem_range] at hmem
        have hx'2 : 2 ≤ x' := two_le_of_one_lt_gcd hmem.2.2.2 hmem.2.1
        have hx'Odd : Odd x' := by
          rcases Nat.even_or_odd x' with hEv | hOdd
          · exact absurd (hAllE x' hEv hx'2 (by omega)) hmem.2.2.1
          · exact hOdd
        have hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p :=
          fun p hp hp2 hpx' hnone =>
            False.elim (no_new_prime_of_odd_le hEEv hAllE hxH hmem.2.2.2 hx'Odd (by omega)
              hp hp2 hpx' hnone)
        refine ⟨hnew, hx'2, E, E, hEEv, hEEv, by omega, le_rfl, by omega, ?_, ?_, ?_, ?_⟩
        · intro e he he2 heE
          exact List.mem_cons_of_mem x' (hAllE e he he2 heE)
        · intro e he hgt
          simp only [List.mem_cons, not_or]
          exact ⟨by omega, hOutE e he hgt⟩
        · intro _
          exact ⟨rfl, by omega⟩
        · intro hEv
          rcases hEv with ⟨m, hm⟩
          rcases hx'Odd with ⟨r, hr⟩
          omega
      · -- Upward step: E + 2 ∈ upSet H x, so x' ≤ E + 2!
        have hSempty : downSet H x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hdown
        obtain ⟨hmem, hmin⟩ := step_of_down_empty hx2 hSempty
        rcases hmem with ⟨hgt, hnotH, hgcd⟩
        have hx'2 : 2 ≤ x' := by omega
        have hE2Ev : Even (E + 2) := by
          rcases hEEv with ⟨m, hm⟩
          exact ⟨m + 1, by omega⟩
        have hE2up : E + 2 ∈ upSet H x := by
          refine ⟨by omega, hOutE (E + 2) hE2Ev (by omega), ?_⟩
          have h2d : 2 ∣ Nat.gcd (E + 2) x :=
            Nat.dvd_gcd (even_iff_two_dvd.mp hE2Ev) (even_iff_two_dvd.mp hxEv)
          have hpos : 0 < Nat.gcd (E + 2) x := Nat.gcd_pos_of_pos_left x (by omega)
          have := Nat.le_of_dvd hpos h2d
          omega
        have hx'le : x' ≤ E + 2 := hmin (E + 2) hE2up
        rcases Nat.even_or_odd x' with hx'Ev | hx'Odd
        · have hx'gtE : E < x' := by
            by_contra hle
            exact hnotH (hAllE x' hx'Ev hx'2 (by omega))
          have hx'eq : x' = E + 2 := by
            rcases hx'Ev with ⟨a, ha⟩
            rcases hEEv with ⟨b, hb⟩
            omega
          have hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p :=
            fun p hp hp2 hpx' hnone =>
              new_prime_of_even_le hEEv hAllE hx'2 hx'Ev (by omega) hp hp2 hpx' hnone
          refine ⟨hnew, hx'2, E, E + 2, hEEv, hE2Ev, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
          · intro e he he2 heE
            exact List.mem_cons_of_mem x' (hAllE e he he2 heE)
          · intro e he hgtE2
            simp only [List.mem_cons, not_or]
            exact ⟨by omega, hOutE e he (by omega)⟩
          · intro hodd
            rcases hx'Ev with ⟨m, hm⟩
            rcases hodd with ⟨r, hr⟩
            omega
          · intro _
            refine ⟨by omega, by omega, ?_, ?_⟩
            · intro e _ h1 h2
              have : e = x' := by omega
              subst this
              exact List.mem_cons_self
            · intro e he h1 h2
              rcases he with ⟨a, ha⟩
              rcases hEEv with ⟨b, hb⟩
              omega
        · have hx'leE1 : x' ≤ E + 1 := by
            rcases hx'Odd with ⟨a, ha⟩
            rcases hEEv with ⟨b, hb⟩
            omega
          have hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p :=
            fun p hp hp2 hpx' hnone =>
              False.elim (no_new_prime_of_odd_le hEEv hAllE hxH hgcd hx'Odd (by omega)
                hp hp2 hpx' hnone)
          refine ⟨hnew, hx'2, E, E, hEEv, hEEv, by omega, le_rfl, by omega, ?_, ?_, ?_, ?_⟩
          · intro e he he2 heE
            exact List.mem_cons_of_mem x' (hAllE e he he2 heE)
          · intro e he hgtE
            simp only [List.mem_cons, not_or]
            refine ⟨?_, hOutE e he hgtE⟩
            intro heq
            subst heq
            rcases he with ⟨a, ha⟩
            rcases hx'Odd with ⟨b, hb⟩
            omega
          · intro _
            exact ⟨rfl, by omega⟩
          · intro hEv
            rcases hEv with ⟨a, ha⟩
            rcases hx'Odd with ⟨b, hb⟩
            omega
  · -- Case 2: x is odd, so B = E and 2 * x ≤ 3 * B
    rcases hOddCase hxOdd with ⟨rfl, hx3B⟩
    by_cases hdown : (downSet H x).Nonempty
    · -- Subcase 2a: downward step from odd x
      obtain ⟨hmem, _⟩ := step_of_down_nonempty hdown
      simp only [downSet, Finset.mem_filter, Finset.mem_range] at hmem
      have hx'2 : 2 ≤ x' := two_le_of_one_lt_gcd hmem.2.2.2 hmem.2.1
      rcases Nat.even_or_odd x' with hx'Ev | hx'Odd
      · have hx'gtB : B < x' := by
          by_contra hle
          exact hmem.2.2.1 (hInB x' hx'Ev hx'2 (by omega))
        have hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p :=
          fun p hp hp2 hpx' hnone =>
            new_prime_of_even_le hBEv hInB hx'2 hx'Ev (by omega) hp hp2 hpx' hnone
        refine ⟨hnew, hx'2, B, x', hBEv, hx'Ev, hB2, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · intro e he he2 heB
          exact List.mem_cons_of_mem x' (hInB e he he2 heB)
        · intro e he hgt
          simp only [List.mem_cons, not_or]
          exact ⟨by omega, hOutE e he (by omega)⟩
        · intro hodd
          rcases hx'Ev with ⟨a, ha⟩
          rcases hodd with ⟨b, hb⟩
          omega
        · intro _
          refine ⟨by omega, le_rfl, ?_, ?_⟩
          · intro e _ h1 h2
            have : e = x' := by omega
            subst this
            exact List.mem_cons_self
          · intro e he h1 h2
            simp only [List.mem_cons, not_or]
            exact ⟨by omega, hOutE e he h1⟩
      · have hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p :=
          fun p hp hp2 hpx' hnone =>
            False.elim (no_new_prime_of_odd_le hBEv hInB hxH hmem.2.2.2 hx'Odd (by omega)
              hp hp2 hpx' hnone)
        refine ⟨hnew, hx'2, B, B, hBEv, hBEv, hB2, le_rfl, by omega, ?_, ?_, ?_, ?_⟩
        · intro e he he2 heB
          exact List.mem_cons_of_mem x' (hInB e he he2 heB)
        · intro e he hgt
          simp only [List.mem_cons, not_or]
          refine ⟨?_, hOutE e he hgt⟩
          intro heq
          subst heq
          rcases he with ⟨a, ha⟩
          rcases hx'Odd with ⟨b, hb⟩
          omega
        · intro _
          exact ⟨rfl, by omega⟩
        · intro hEv
          rcases hEv with ⟨a, ha⟩
          rcases hx'Odd with ⟨b, hb⟩
          omega
    · -- Subcase 2b: upward step from odd x
      have hSempty : downSet H x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hdown
      obtain ⟨hmem, hmin⟩ := step_of_down_empty hx2 hSempty
      rcases hmem with ⟨hgt, hnotH, hgcd⟩
      have hx'2 : 2 ≤ x' := by omega
      let q := x.minFac
      have hqPrime : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ x := Nat.minFac_dvd x
      have hq2 : 2 < q := by
        have hge2 := hqPrime.two_le
        by_contra hle
        have hqeq : q = 2 := by omega
        rw [hqeq] at hqdvd
        rcases hxOdd with ⟨m, hm⟩
        rcases hqdvd with ⟨r, hr⟩
        omega
      have h2qH : 2 * q ∈ H := hP q hqPrime hq2 ⟨x, hxH, hqdvd⟩
      have h2qB : 2 * q ≤ B := by
        by_contra hlt
        exact hOutE (2 * q) ⟨q, by ring⟩ (by omega) h2qH
      by_cases hxqB : B < x + q
      · -- Sub-subcase 2b(i): B < x + q, so x' = x + q (even) and x' ≤ 2 * B!
        have hxqEv : Even (x + q) := by
          rcases hxOdd with ⟨a, ha⟩
          have hqOdd : Odd q := hqPrime.odd_of_ne_two (by omega)
          rcases hqOdd with ⟨b, hb⟩
          exact ⟨a + b + 1, by omega⟩
        have hxqup : x + q ∈ upSet H x := by
          refine ⟨by omega, hOutE (x + q) hxqEv hxqB, ?_⟩
          have hqd : q ∣ Nat.gcd (x + q) x := Nat.dvd_gcd (dvd_add hqdvd dvd_rfl) hqdvd
          have hpos : 0 < Nat.gcd (x + q) x := Nat.gcd_pos_of_pos_left x (by omega)
          have := Nat.le_of_dvd hpos hqd
          omega
        have hx'le : x' ≤ x + q := hmin (x + q) hxqup
        have hx'ge : x + q ≤ x' := by
          let r := (Nat.gcd x' x).minFac
          have hgcd' : 1 < Nat.gcd x' x := hgcd
          have hrPrime : r.Prime := Nat.minFac_prime (by omega)
          have hrdvdG : r ∣ Nat.gcd x' x := Nat.minFac_dvd (Nat.gcd x' x)
          have hrdvdx' : r ∣ x' := hrdvdG.trans (Nat.gcd_dvd_left x' x)
          have hrdvdx : r ∣ x := hrdvdG.trans (Nat.gcd_dvd_right x' x)
          have hqr : q ≤ r := Nat.minFac_le_of_dvd hrPrime.two_le hrdvdx
          have hrdiff : r ∣ x' - x := Nat.dvd_sub hrdvdx' hrdvdx
          have hrle : r ≤ x' - x := Nat.le_of_dvd (by omega) hrdiff
          omega
        have hx'eq : x' = x + q := by omega
        have hx'Ev : Even x' := hx'eq ▸ hxqEv
        have hx'2B : x' ≤ 2 * B := by omega
        have hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p :=
          fun p hp hp2 hpx' hnone =>
            new_prime_of_even_le hBEv hInB hx'2 hx'Ev hx'2B hp hp2 hpx' hnone
        refine ⟨hnew, hx'2, B, x', hBEv, hx'Ev, hB2, by omega, hx'2B, ?_, ?_, ?_, ?_⟩
        · intro e he he2 heB
          exact List.mem_cons_of_mem x' (hInB e he he2 heB)
        · intro e he hgt'
          simp only [List.mem_cons, not_or]
          exact ⟨by omega, hOutE e he (by omega)⟩
        · intro hodd
          rcases hx'Ev with ⟨a, ha⟩
          rcases hodd with ⟨b, hb⟩
          omega
        · intro _
          refine ⟨by omega, le_rfl, ?_, ?_⟩
          · intro e _ h1 h2
            have : e = x' := by omega
            subst this
            exact List.mem_cons_self
          · intro e he h1 h2
            simp only [List.mem_cons, not_or]
            exact ⟨by omega, hOutE e he h1⟩
      · -- Sub-subcase 2b(ii): x + q ≤ B
        let e0 := (B / (2 * q) + 1) * (2 * q)
        have he0gtB : B < e0 := by
          dsimp [e0]
          rw [Nat.add_mul, Nat.one_mul, mul_comm (B / (2 * q))]
          have hmod := Nat.div_add_mod B (2 * q)
          have hlt := Nat.mod_lt B (show 0 < 2 * q by omega)
          omega
        have he0le : e0 ≤ B + 2 * q := by
          dsimp [e0]
          rw [Nat.add_mul, Nat.one_mul, mul_comm (B / (2 * q))]
          have hmod := Nat.div_add_mod B (2 * q)
          omega
        have he0Ev : Even e0 := ⟨(B / (2 * q) + 1) * q, by dsimp [e0]; ring⟩
        have he0up : e0 ∈ upSet H x := by
          refine ⟨by omega, hOutE e0 he0Ev he0gtB, ?_⟩
          have hqe0 : q ∣ e0 := ⟨(B / (2 * q) + 1) * 2, by dsimp [e0]; ring⟩
          have hqd : q ∣ Nat.gcd e0 x := Nat.dvd_gcd hqe0 hqdvd
          have hpos : 0 < Nat.gcd e0 x := Nat.gcd_pos_of_pos_left x (by omega)
          have := Nat.le_of_dvd hpos hqd
          omega
        have hx'le0 : x' ≤ e0 := hmin e0 he0up
        rcases Nat.even_or_odd x' with hx'Ev | hx'Odd
        · have hx'gtB : B < x' := by
            by_contra hle
            exact hnotH (hInB x' hx'Ev hx'2 (by omega))
          have hx'2B : x' ≤ 2 * B := by omega
          have hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p :=
            fun p hp hp2 hpx' hnone =>
              new_prime_of_even_le hBEv hInB hx'2 hx'Ev hx'2B hp hp2 hpx' hnone
          refine ⟨hnew, hx'2, B, x', hBEv, hx'Ev, hB2, by omega, hx'2B, ?_, ?_, ?_, ?_⟩
          · intro e he he2 heB
            exact List.mem_cons_of_mem x' (hInB e he he2 heB)
          · intro e he hgt'
            simp only [List.mem_cons, not_or]
            exact ⟨by omega, hOutE e he (by omega)⟩
          · intro hodd
            rcases hx'Ev with ⟨a, ha⟩
            rcases hodd with ⟨b, hb⟩
            omega
          · intro _
            refine ⟨by omega, le_rfl, ?_, ?_⟩
            · intro e _ h1 h2
              have : e = x' := by omega
              subst this
              exact List.mem_cons_self
            · intro e he h1 h2
              simp only [List.mem_cons, not_or]
              exact ⟨by omega, hOutE e he h1⟩
        · -- Odd x': prove 2 * x' ≤ 3 * B
          have hx'3B : 2 * x' ≤ 3 * B := by
            by_cases h4q : 4 * q ≤ B
            · omega
            · -- B < 4 * q forces x = q (prime) and x' = 3 * q!
              have hxq : x = q := by
                rcases hqdvd with ⟨t, ht⟩
                have ht1 : 1 ≤ t := by
                  rcases t with _ | t
                  · simp at ht; omega
                  · omega
                by_contra hne
                have ht2 : 2 ≤ t := by
                  by_contra hlt
                  have : t = 1 := by omega
                  subst this
                  omega
                have htmfPrime : t.minFac.Prime := Nat.minFac_prime (by omega)
                have htmfdvd : t.minFac ∣ x := by
                  rw [ht]
                  exact dvd_mul_of_dvd_right (Nat.minFac_dvd t) q
                have hqlet : q ≤ t :=
                  (Nat.minFac_le_of_dvd htmfPrime.two_le htmfdvd).trans
                    (Nat.minFac_le (by omega))
                have h3q : 3 * q ≤ q * t := by
                  rw [mul_comm q t]
                  exact Nat.mul_le_mul_right q (by omega)
                omega
              have h4qup : 4 * q ∈ upSet H x := by
                refine ⟨by omega, hOutE (4 * q) ⟨2 * q, by ring⟩ (by omega), ?_⟩
                rw [hxq]
                have : Nat.gcd (4 * q) q = q := by
                  rw [Nat.gcd_comm]
                  exact Nat.gcd_eq_left ⟨4, by ring⟩
                omega
              have hx'le4q : x' ≤ 4 * q := hmin (4 * q) h4qup
              have hqdvdx' : q ∣ x' := by
                have hgcd' : 1 < Nat.gcd x' q := by simpa [x', hxq] using hgcd
                by_contra hndvd
                have hcop : Nat.Coprime q x' := hqPrime.coprime_iff_not_dvd.mpr hndvd
                rw [Nat.gcd_comm, hcop.gcd_eq_one] at hgcd'
                omega
              rcases hqdvdx' with ⟨s, hs⟩
              have hsOdd : Odd s := by
                rcases Nat.even_or_odd s with ⟨u, rfl⟩ | hodd
                · exact absurd ⟨q * u, by rw [hs]; ring⟩ (Nat.not_even_iff_odd.mpr hx'Odd)
                · exact hodd
              have hsle4 : s ≤ 4 :=
                Nat.le_of_mul_le_mul_left (by rw [← hs, mul_comm q 4]; exact hx'le4q) (by omega)
              have hsle3 : s ≤ 3 := by
                rcases hsOdd with ⟨u, rfl⟩
                omega
              have hx'le3q : x' ≤ 3 * q := by
                rw [hs, mul_comm q s]
                exact Nat.mul_le_mul_right q hsle3
              omega
          have hnew : ∀ p : ℕ, p.Prime → 2 < p → p ∣ x' → (∀ y ∈ H, ¬ p ∣ y) → x' = 2 * p :=
            fun p hp hp2 hpx' hnone =>
              False.elim (no_new_prime_of_odd_le hBEv hInB hxH hgcd hx'Odd hx'3B
                hp hp2 hpx' hnone)
          refine ⟨hnew, hx'2, B, B, hBEv, hBEv, hB2, le_rfl, by omega, ?_, ?_, ?_, ?_⟩
          · intro e he he2 heB
            exact List.mem_cons_of_mem x' (hInB e he he2 heB)
          · intro e he hgt'
            simp only [List.mem_cons, not_or]
            refine ⟨?_, hOutE e he hgt'⟩
            intro heq
            subst heq
            rcases he with ⟨a, ha⟩
            rcases hx'Odd with ⟨b, hb⟩
            omega
          · intro _
            exact ⟨rfl, hx'3B⟩
          · intro hEv
            rcases hEv with ⟨a, ha⟩
            rcases hx'Odd with ⟨b, hb⟩
            omega

private lemma inv_all (k : ℕ) : Inv k := by
  induction k with
  | zero => exact inv_zero
  | succ k ih => exact (inv_step k ih).2

end OMAProofA387523

theorem OMA.solution : type_of% @OMA.S_oeis_a387523.main := by
  intro p hp hp2 n hn hpa hfirst
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · simp only [OMA.S_oeis_a387523.a, ite_true] at hpa
      have := Nat.le_of_dvd (by omega) hpa
      omega
    · have ha2 : OMA.S_oeis_a387523.a 2 = 2 := by
        simp [OMA.S_oeis_a387523.a, OMA.S_oeis_a387523.hist]
      rw [ha2] at hpa
      have := Nat.le_of_dvd (by omega) hpa
      omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  have hnone : ∀ y ∈ OMA.S_oeis_a387523.hist k, ¬ p ∣ y := by
    intro y hy
    rw [OMAProofA387523.mem_hist_iff] at hy
    rcases hy with ⟨m, hm1, hm2, rfl⟩
    exact hfirst m hm1 (by omega)
  have ha : OMA.S_oeis_a387523.a (k + 3) = (OMA.S_oeis_a387523.hist (k + 1)).headD 0 :=
    OMAProofA387523.a_add_two (k + 1)
  rw [ha] at hpa ⊢
  exact (OMAProofA387523.inv_step k (OMAProofA387523.inv_all k)).1 p hp hp2 hpa hnone
