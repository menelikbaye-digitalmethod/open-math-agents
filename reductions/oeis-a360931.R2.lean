import OMAStatements.S_oeis_a360931

/-!
Every odd integer at least three occurs. If an odd `m` were missing,
it would eventually never be eligible. An even term then cannot be followed
by an odd term. An all-odd tail is impossible because an increase leaves a
smaller unchosen even candidate by subtracting an odd prime factor. An
all-even tail progresses by two and eventually makes `m` eligible via a
prime divisor of `m - 2`.

Thus for surjectivity it suffices to prove that consecutive even terms occur
arbitrarily late. The known fixed points are checked against the literal
greedy rule by a bounded computation in the Lean kernel.
-/

-- Credit: @samyycX

open Filter

namespace OMA.R_oeis_a360931_R2

open OMA.S_oeis_a360931

/-- There are arbitrarily late adjacent even terms. -/
def H1 : Prop := ∀ B : ℕ, ∃ k ≥ B, Even (a k) ∧ Even (a (k + 1))

/-- There are no more fixed points after the checked prefix. -/
def H2 : Prop := ∀ n > 66, a n ≠ n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 7500000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360931.main := by
  intro adjacent large
  let eligible (f : ℕ → ℕ) (n m : ℕ) : Prop :=
    ∃ p : ℕ, p.Prime ∧ p ∣ f n ∧ f (n + 1) ≡ m [MOD p]

  let Greedy (f : ℕ → ℕ) : Prop :=
    ∀ n m, 2 ≤ m → (∀ i ≤ n + 1, f i ≠ m) → eligible f n m → f (n + 2) ≤ m

  have threshold {f : ℕ → ℕ} (hf : Function.Injective f) (m : ℕ) :
      ∃ N, ∀ n ≥ N, m < f n := by
    exact eventually_atTop.mp ((tendsto_atTop.1 hf.nat_tendsto_atTop) (m + 1))

  have prefix_bound (f : ℕ → ℕ) (N : ℕ) : ∃ C, ∀ i < N, f i ≤ C := by
    exact ⟨(Finset.range N).sup f, fun i hi => Finset.le_sup (f := f) (Finset.mem_range.mpr hi)⟩

  have missing_ineligible {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      {m : ℕ} (hm : 2 ≤ m) (hmiss : ∀ i, f i ≠ m) :
      ∃ N, ∀ n ≥ N, ¬ eligible f n m := by
    obtain ⟨N, hN⟩ := threshold hinj m
    exact ⟨N, fun n hn hel =>
      (not_le_of_gt (hN (n + 2) (by omega))) (hg n m hm (fun i _ => hmiss i) hel)⟩

  have not_eventually_odd {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      (hv : ∀ n, eligible f n (f (n + 2))) : ¬ ∃ N, ∀ n ≥ N, Odd (f n) := by
    rintro ⟨N, hN⟩
    obtain ⟨C, hC⟩ := prefix_bound f N
    obtain ⟨K, hK⟩ := threshold hinj (C + 2)
    let B := max N K
    have down (n : ℕ) (hn : B ≤ n) : f (n + 2) ≤ f (n + 1) := by
      by_contra! hup
      obtain ⟨p, hp, hpf, hmod⟩ := hv n
      have hpo := (hN n (by omega)).of_dvd_nat hpf
      have hyo := hN (n + 2) (by omega)
      have hdiv := hmod.dvd'
      have hpbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hup) hdiv
      let z := f (n + 2) - p
      have hz : f (n + 1) ≤ z := by unfold z; omega
      have hzb : C + 2 < z := (hK (n + 1) (by omega)).trans_le hz
      have hze : Even z := by
        unfold z
        obtain ⟨a, ha⟩ := hpo
        obtain ⟨b, hb⟩ := hyo
        refine ⟨b - a, ?_⟩
        omega
      have hzunused (i : ℕ) (_ : i ≤ n + 1) : f i ≠ z := by
        intro heq
        by_cases hi : i < N
        · have := hC i hi
          omega
        · obtain ⟨a, ha⟩ := hN i (by omega)
          obtain ⟨b, hb⟩ := hze
          omega
      have hzp : z + p = f (n + 2) := by unfold z; omega
      have heq : z ≡ f (n + 2) [MOD p] := by
        rw [← hzp]
        exact (Nat.add_mod_right z p).symm
      have high := hg n z (by omega) hzunused ⟨p, hp, hpf, hmod.trans heq.symm⟩
      have := hp.pos
      omega
    have bounded (j : ℕ) : f (B + 1 + j) ≤ f (B + 1) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have h := down (B + j) (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.trans (by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih)
    obtain ⟨J, hJ⟩ := threshold hinj (f (B + 1))
    exact (not_le_of_gt (hJ (B + 1 + J) (by omega))) (bounded J)

  have even_tail_progression {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      {N : ℕ} (hN : ∀ n ≥ N, Even (f n)) :
      ∃ B, N + 2 ≤ B ∧ ∀ n ≥ B, f (n + 1) = f n + 2 := by
    have helper (n m : ℕ) (hn : N ≤ n) (hm : 2 ≤ m) (he : Even m)
        (hu : ∀ i ≤ n + 1, f i ≠ m) : f (n + 2) ≤ m := by
      apply hg n m hm hu
      refine ⟨2, Nat.prime_two, even_iff_two_dvd.mp (hN n hn), ?_⟩
      exact (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp (hN (n + 1) (by omega)))).trans
        (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp he)).symm
    have increasing {n k : ℕ} (hn : N + 2 ≤ n) (hk : n < k) (h2 : 2 ≤ f k) : f n < f k := by
      have hs : n - 2 + 2 = n := by omega
      have h := helper (n - 2) (f k) (by omega) h2 (hN k (by omega))
        (fun i hi he => by have := hinj he; omega)
      rw [hs] at h
      exact lt_of_le_of_ne h (fun he => (ne_of_lt hk) (hinj he))
    obtain ⟨C, hC⟩ := prefix_bound f (N + 2)
    obtain ⟨K, hK⟩ := threshold hinj (C + 2)
    let B := max (N + 2) K
    refine ⟨B, le_max_left _ _, fun n hn => ?_⟩
    have hb : C + 2 < f n := hK n (by omega)
    have hstep : f n < f (n + 1) := increasing (by omega) (by omega) (by
      have := hK (n + 1) (by omega); omega)
    have hx (i : ℕ) (hi : i ≤ n) : f i ≠ f n + 2 := by
      intro heq
      by_cases hi' : i < N + 2
      · have := hC i hi'
        omega
      · by_cases hin : i = n
        · subst i; omega
        · have := increasing (n := i) (k := n) (by omega) (by omega) (by omega)
          omega
    have hsmall := helper (n - 1) (f n + 2) (by omega) (by omega)
      ((hN n (by omega)).add (by decide)) (fun i hi => hx i (by omega))
    rw [show n - 1 + 2 = n + 1 by omega] at hsmall
    obtain ⟨a, ha⟩ := hN n (by omega)
    obtain ⟨b, hb'⟩ := hN (n + 1) (by omega)
    omega

  -- Every odd integer at least three occurs in the greedy orbit from `2, 3`.
  have covers_odds {f : ℕ → ℕ} (hinj : Function.Injective f) (hg : Greedy f)
      (hv : ∀ n, eligible f n (f (n + 2))) (h3 : f 1 = 3)
      {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) : ∃ n, f n = m := by
    by_contra! hmiss
    have hm5 : 5 ≤ m := by
      obtain ⟨k, hk⟩ := hmo
      have hne := hmiss 1
      omega
    obtain ⟨N, hN⟩ := missing_ineligible hinj hg (by omega : 2 ≤ m) hmiss
    have propagate (n : ℕ) (hn : N ≤ n) (he : Even (f n)) : Even (f (n + 1)) := by
      rcases (f (n + 1)).even_or_odd with hi | ho
      · exact hi
      · exfalso
        refine hN n hn ⟨2, Nat.prime_two, even_iff_two_dvd.mp he, ?_⟩
        obtain ⟨k, hk⟩ := ho
        obtain ⟨j, hj⟩ := hmo
        change f (n + 1) % 2 = m % 2
        omega
    obtain ⟨M, hMN, hM⟩ : ∃ M ≥ N, Even (f M) := by
      by_contra! h
      apply not_eventually_odd hinj hg hv
      exact ⟨N, fun n hn => ((f n).even_or_odd).resolve_left (h n hn)⟩
    have allEven (n : ℕ) (hn : M ≤ n) : Even (f n) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction j with
      | zero => simpa using hM
      | succ j ih => exact propagate (M + j) (by omega) (ih (by omega))
    obtain ⟨B, hBM, hB⟩ := even_tail_progression hinj hg allEven
    have progression (j : ℕ) : f (B + j) = f B + 2 * j := by
      induction j with
      | zero => simp
      | succ i ih =>
        rw [show B + (i + 1) = B + i + 1 by omega, hB (B + i) (by omega), ih]
        omega
    let p := (m - 2).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m - 2 := Nat.minFac_dvd _
    obtain ⟨c, hc⟩ := allEven B (by omega)
    let j := p * (c + 1) - c
    have hj : c ≤ p * (c + 1) := by
      calc c ≤ c + 1 := Nat.le_succ c
        _ = 1 * (c + 1) := (one_mul _).symm
        _ ≤ p * (c + 1) := Nat.mul_le_mul_right _ hp.one_lt.le
    have hdiv : p ∣ f (B + j) := by
      rw [progression j, hc]
      refine ⟨2 * (c + 1), ?_⟩
      have heq : c + j = p * (c + 1) := by unfold j; omega
      calc c + c + 2 * j = 2 * (c + j) := by omega
        _ = p * (2 * (c + 1)) := by rw [heq]; ring
    refine hN (B + j) (by omega) ⟨p, hp, hdiv, ?_⟩
    have heq := Nat.modEq_zero_iff_dvd.mpr hdiv |>.trans (Nat.modEq_zero_iff_dvd.mpr hpm).symm
    have hplus := heq.add_right 2
    rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at hplus
    simpa only [hB (B + j) (by omega)] using hplus


  have gcd_iff (u v m : ℕ) (hu : 0 < u) :
      1 < Nat.gcd (Int.natAbs ((m : ℤ) - v)) u ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ v ≡ m [MOD p] := by
    constructor
    · intro h
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
      refine ⟨p, hp, dvd_trans hpd (Nat.gcd_dvd_right _ _), Nat.modEq_iff_dvd.mpr ?_⟩
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_left _ _)))
    · rintro ⟨p, hp, hpu, hv⟩
      have hpd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp hv))
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu) (Nat.dvd_gcd hpd hpu))

  let Candidates (l : List ℕ) : Set ℕ :=
    {m | 1 < m ∧ m ∉ l ∧ 1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)}

  have candidates_nonempty {l : List ℕ} (hl : 1 < l.getD 1 0) :
      (Candidates l).Nonempty := by
    let m := l.getD 0 0 + (l.sum + 2) * l.getD 1 0
    have hmul : l.sum + 2 ≤ (l.sum + 2) * l.getD 1 0 := by
      simpa only [mul_one] using Nat.mul_le_mul_left (l.sum + 2) (by omega : 1 ≤ l.getD 1 0)
    have hm : l.sum + 2 ≤ m := by unfold m; omega
    have hI : (l.getD 1 0 : ℤ) ∣ (m : ℤ) - (l.getD 0 0 : ℤ) := by
      refine ⟨(l.sum : ℤ) + 2, ?_⟩
      unfold m
      push_cast
      ring
    have hd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hI)
    exact ⟨m, by omega, fun h => by have := List.le_sum_of_mem h; omega,
      hl.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd hd dvd_rfl))⟩

  have next_mem {l : List ℕ} (hl : 1 < l.getD 1 0) : next l ∈ Candidates l :=
    Nat.sInf_mem (candidates_nonempty hl)

  let orbit (n : ℕ) : ℕ := (terms n).getD 1 0

  have orbit_next (n : ℕ) : orbit (n + 2) = next (terms n) := rfl

  have orbit_last (n : ℕ) : orbit (n + 1) = (terms n).getD 0 0 := rfl

  have orbit_gt_pair (n : ℕ) : 1 < orbit n ∧ 1 < orbit (n + 1) := by
    induction n with
    | zero => exact (by decide : 1 < 2 ∧ 1 < 3)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [orbit_next n]
      exact (next_mem ih.1).1

  have mem_terms (m n : ℕ) : m ∈ terms n ↔ ∃ i ≤ n + 1, orbit i = m := by
    induction n with
    | zero =>
      constructor
      · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨0, by decide, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
    | succ n ih =>
      rw [terms, List.mem_cons, ← orbit_next, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨n + 2, by omega, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases he : i = n + 2
        · exact Or.inl (by rw [he])
        · exact Or.inr ⟨i, by omega, rfl⟩

  have orbit_inj : Function.Injective orbit := by
    have hneq {i j : ℕ} (hij : i < j) : orbit i ≠ orbit j := by
      intro heq
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          have hi : i = 0 := by omega
          subst i
          cases (show (2 : ℕ) = 3 from heq)
        | succ j =>
          have hn := (next_mem (orbit_gt_pair j).1).2.1
          exact hn ((mem_terms _ _).mpr ⟨i, by omega, heq.trans (orbit_next j)⟩)
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (hneq h heq).elim
    · exact h
    · exact (hneq h heq.symm).elim

  have orbit_greedy : Greedy orbit := by
    intro n m hm hu he
    rw [orbit_next]
    change sInf (Candidates (terms n)) ≤ m
    apply Nat.sInf_le
    change 1 < m ∧ m ∉ terms n ∧ _
    refine ⟨by omega, fun hm => ?_, ?_⟩
    · obtain ⟨i, hi, h⟩ := (mem_terms m n).mp hm
      exact hu i hi h
    · rw [← orbit_last]
      exact (gcd_iff _ _ _ ((orbit_gt_pair n).1.trans' Nat.zero_lt_one)).mpr he

  have orbit_valid (n : ℕ) : eligible orbit n (orbit (n + 2)) := by
    rw [orbit_next]
    exact (gcd_iff _ _ _ ((orbit_gt_pair n).1.trans' Nat.zero_lt_one)).mp
      (next_mem (orbit_gt_pair n).1).2.2

  have a_succ (n : ℕ) : a (n + 1) = orbit n := by
    have hlen (i : ℕ) : (terms i).length = i + 2 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [terms, List.length_cons, ih]
    unfold a
    rw [Nat.add_sub_cancel, List.getD_reverse n (by rw [hlen]; omega), hlen]
    rw [show n + 1 + 2 - 1 - n = 2 by omega]
    rfl

  have covers_odds_exact {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) :
      ∃ n ≥ 1, a n = m := by
    obtain ⟨n, hn⟩ := covers_odds orbit_inj orbit_greedy orbit_valid rfl hm hmo
    exact ⟨n + 1, by omega, (a_succ n).trans hn⟩

  have fixed_up_to_66 (n : ℕ) (hn : 1 ≤ n) (hb : n ≤ 66) :
      a n = n ↔ n = 10 ∨ n = 16 ∨ n = 42 ∨ n = 52 ∨ n = 66 := by
    let test (l : List ℕ) (m : ℕ) : Bool :=
      decide (1 < m ∧ m ∉ l ∧
        1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0))
    let first (l : List ℕ) := (List.range 128).find? (test l)
    let trial : ℕ → List ℕ := Nat.rec [3, 2] (fun _ l => ((first l).getD 0) :: l)
    have success : ∀ j : Fin 65, (first (trial j.val)).isSome := by decide +kernel
    have bridge {l : List ℕ} {m : ℕ} (h : first l = some m) : next l = m := by
      obtain ⟨hm, _, hleast⟩ := List.find?_range_eq_some.mp h
      have good : m ∈ Candidates l := by
        dsimp only [Candidates, Set.mem_ofPred_eq]
        exact of_decide_eq_true hm
      have first_le : next l ≤ m := Nat.sInf_le good
      have first_good : next l ∈ Candidates l := Nat.sInf_mem ⟨m, good⟩
      by_contra! hne
      have hh := hleast (next l) (lt_of_le_of_ne first_le hne)
      have hp : test l (next l) = true := by
        dsimp only [Candidates, Set.mem_ofPred_eq] at first_good
        exact decide_eq_true first_good
      simp [hp] at hh
    have correct (j : ℕ) (hj : j ≤ 65) : terms j = trial j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [terms, ih (by omega)]
        change next (trial j) :: trial j = ((first (trial j)).getD 0) :: trial j
        have hsome := success ⟨j, by omega⟩
        cases hh : first (trial j) with
        | none => simp [hh] at hsome
        | some m => exact congrArg (· :: trial j) (bridge hh)
    have fixed : ∀ j : Fin 66,
        (trial j.val).getD 1 0 = j.val + 1 ↔
          j.val + 1 = 10 ∨ j.val + 1 = 16 ∨ j.val + 1 = 42 ∨
            j.val + 1 = 52 ∨ j.val + 1 = 66 := by decide +kernel
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 j, a_succ]
    change (terms j).getD 1 0 = j + 1 ↔ _
    rw [correct j (by omega)]
    exact fixed ⟨j, by omega⟩

  have a_at {n : ℕ} (hn : 1 ≤ n) : a n = orbit (n - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [Nat.add_comm 1 j] using a_succ j
  have even_coverage {m : ℕ} (hm : 2 ≤ m) (hmE : Even m) : ∃ n ≥ 1, a n = m := by
    by_contra! miss
    have miss_orbit (n : ℕ) : orbit n ≠ m := by
      exact fun h => miss (n + 1) (by omega) ((a_succ n).trans h)
    obtain ⟨N, hN⟩ := missing_ineligible orbit_inj orbit_greedy hm miss_orbit
    obtain ⟨k, hk, hkE, hk'E⟩ := adjacent (N + 1)
    have hk₁ : 1 ≤ k := by omega
    have hk₂ : 1 ≤ k + 1 := by omega
    rw [a_at hk₁] at hkE
    rw [a_at hk₂, Nat.add_sub_cancel] at hk'E
    apply hN (k - 1) (by omega)
    change ∃ p : ℕ, p.Prime ∧ p ∣ orbit (k - 1) ∧ orbit (k - 1 + 1) ≡ m [MOD p]
    rw [show k - 1 + 1 = k by omega]
    exact ⟨2, Nat.prime_two, even_iff_two_dvd.mp hkE,
      (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hk'E)).trans
        (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hmE)).symm⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    rw [a_at hn]
    exact (orbit_gt_pair (n - 1)).1
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [a_at hi, a_at hj] at he
    have := orbit_inj he
    omega
  · intro m hm
    change 2 ≤ m at hm
    rcases m.even_or_odd with he | ho
    · exact even_coverage hm he
    · have hm₃ : 3 ≤ m := by obtain ⟨k, hk⟩ := ho; omega
      exact covers_odds_exact hm₃ ho
  · ext n
    change (1 ≤ n ∧ a n = n) ↔ n ∈ ({10, 16, 42, 52, 66} : Set ℕ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h : 1 ≤ n ∧ n ≤ 66
    · rw [and_iff_right h.1, fixed_up_to_66 n h.1 h.2]
    · constructor
      · rintro ⟨hn, he⟩
        exact (large n (by omega) he).elim
      · intro hn
        omega

end OMA.R_oeis_a360931_R2
