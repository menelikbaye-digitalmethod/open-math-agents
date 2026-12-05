import OMAStatements.S_oeis_a347306

open OMA.S_oeis_a347306

open Filter

private theorem occurs_of_frequent {s : ℕ → ℕ} (hs : olson s) (hsinf : Tendsto s atTop atTop)
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (hf : ∀ N, ∃ n ≥ N, p ∣ s n + 1) : ∃ n, s n = m := by
  by_contra! hmissing
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsinf.eventually_ge_atTop (m + 1))
  obtain ⟨n, hn, hpn⟩ := hf N
  have hc : candidate s n m := by
    refine ⟨hm, fun i _ => hmissing i, by have := hN n hn; omega, ?_⟩
    exact lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m (by omega)) (Nat.dvd_gcd hpm hpn))
  have hle := (hs.2 n).2 hc
  have hgt := hN (n + 1) (by omega)
  omega

private theorem no_prime_chain (s : ℕ → ℕ) (hp : ∀ n, (s n).Prime)
    (he : ∀ n, s (n + 1) = 2 * s n + 1) (hodd : Odd (s 0)) : False := by
  let p := s 0
  have hpr : p.Prime := hp 0
  have hpgt : 2 < p := by
    obtain ⟨a, ha⟩ := hodd
    have := hpr.two_le
    change s 0 = _ at ha
    dsimp [p] at *
    omega
  have form (n : ℕ) : s n + 1 = 2 ^ n * (p + 1) := by
    induction n with
    | zero => simp [p]
    | succ n ih => rw [he, pow_succ, mul_comm (2 ^ n) 2, Nat.mul_assoc, ← ih]; omega
  have hc : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rintro ⟨d, hd⟩
    obtain ⟨j, hj⟩ := hodd
    change s 0 = _ at hj
    dsimp [p] at hd
    omega)
  have hfer := Nat.ModEq.pow_card_sub_one_eq_one hpr hc
  have hz : (s (p - 1) : ZMod p) + 1 = 1 := by
    have he' := congrArg (fun n : ℕ => (n : ZMod p)) (form (p - 1))
    have hpow : ((2 : ℕ) ^ (p - 1) : ZMod p) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ p).2 hfer
    push_cast at he' hpow
    simpa [hpow] using he'
  have hd : p ∣ s (p - 1) := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hz)
  have hne : p < s (p - 1) := by
    have hinc : StrictMono s := strictMono_nat_of_lt_succ (fun n => by rw [he]; omega)
    exact hinc (by omega : 0 < p - 1)
  exact (ne_of_gt hne) (((Nat.prime_dvd_prime_iff_eq hpr (hp (p - 1))).mp hd).symm)

theorem OMA.solution : type_of% @OMA.S_oeis_a347306.main := by
  classical
  intro s hs m hm
  have hpos (n : ℕ) : 0 < s n := by
    cases n with
    | zero => simp [hs.1]
    | succ n => exact (hs.2 n).1.1
  have hinj : Function.Injective s := by
    intro i j hij
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hlt
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact (hs.2 j).1.2.1 i (by omega) hij
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact (hs.2 i).1.2.1 j (by omega) hij.symm
  have hInf := hinj.nat_tendsto_atTop
  have odd_often (N : ℕ) : ∃ n ≥ N, Odd (s n) := by
    by_contra! hno
    have heven (n : ℕ) (hn : N ≤ n) : Even (s n) := Nat.not_odd_iff_even.mp (hno n hn)
    let M := (Finset.range N).sup s
    have odd_missing (k : ℕ) (ho : Odd k) (hk : M < k) : ∀ n, s n ≠ k := by
      intro n he
      by_cases hn : n < N
      · have hle : s n ≤ M := Finset.le_sup (f := s) (Finset.mem_range.mpr hn)
        omega
      · exact hno n (by omega) (he ▸ ho)
    have finite_divisors (p : ℕ) (hp : p.Prime) : ∃ B, ∀ n ≥ B, ¬ p ∣ s n + 1 := by
      by_contra! hh
      by_cases h2 : p = 2
      · subst p
        obtain ⟨n, hn, hd⟩ := hh N
        obtain ⟨a, ha⟩ := heven n hn
        obtain ⟨b, hb⟩ := hd
        omega
      · have hpodd := hp.odd_of_ne_two h2
        let k := p * (2 * M + 1)
        have hk : M < k := by dsimp [k]; nlinarith [hp.two_le]
        have ho : Odd k := hpodd.mul ⟨M, by omega⟩
        obtain ⟨i, hi⟩ := occurs_of_frequent hs hInf hp (by omega : 0 < k)
          (dvd_mul_right p (2 * M + 1)) hh
        exact odd_missing k ho hk i hi
    have uniform (b : ℕ) : ∃ B ≥ N, ∀ n ≥ B, ∀ p ≤ b, p.Prime → ¬ p ∣ s n + 1 := by
      induction b with
      | zero => exact ⟨N, le_rfl, fun n hn p hp hpr => by have := hpr.two_le; omega⟩
      | succ b ih =>
        obtain ⟨B, hBN, hB⟩ := ih
        by_cases hp : (b + 1).Prime
        · obtain ⟨C, hC⟩ := finite_divisors (b + 1) hp
          refine ⟨max B C, by omega, fun n hn p hpb hpr => ?_⟩
          by_cases he : p = b + 1
          · subst p; exact hC n (by omega)
          · exact hB n (by omega) p (by omega) hpr
        · exact ⟨B, hBN, fun n hn p hpb hpr =>
            hB n hn p (by
              by_contra! he
              apply hp
              convert hpr using 1 <;> omega) hpr⟩
    obtain ⟨B, hBN, hB⟩ := uniform M
    have prime_j (n : ℕ) (hn : B ≤ n) : (s n + 1).Prime := by
      by_contra hcomp
      let j := s n + 1
      let p := j.minFac
      have hj : 2 ≤ j := by have := hpos n; dsimp [j]; omega
      have hp : p.Prime := Nat.minFac_prime (by omega : j ≠ 1)
      have hpd : p ∣ j := Nat.minFac_dvd j
      have hpm : M < p := by by_contra! hle; exact hB n hn p hle hp hpd
      have hpj : p < j := (Nat.not_prime_iff_minFac_lt hj).mp hcomp
      have hjodd : Odd j := by obtain ⟨a, ha⟩ := heven n (by omega); exact ⟨a, by dsimp [j]; omega⟩
      have hpo := hp.odd_of_ne_two (by
        intro hp2
        rw [hp2] at hpd
        obtain ⟨a, ha⟩ := hjodd
        obtain ⟨b, hb⟩ := hpd
        omega)
      have hpc : candidate s n p := by
        exact ⟨hp.pos, fun i _ => odd_missing p hpo hpm i, hpj.ne,
          hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd dvd_rfl hpd))⟩
      have hle : s (n + 1) ≤ p := (hs.2 n).2 hpc
      have hgc := (hs.2 n).1.2.2.2
      let q := ((s (n + 1)).gcd j).minFac
      have hgj : 1 < (s (n + 1)).gcd j := hgc
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ (s (n + 1)).gcd j := Nat.minFac_dvd _
      have hmin : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (dvd_trans hqd (Nat.gcd_dvd_right _ _))
      have hqle : q ≤ s (n + 1) := Nat.le_of_dvd (hpos _) (dvd_trans hqd (Nat.gcd_dvd_left _ _))
      exact hno (n + 1) (by omega) (show Odd (s (n + 1)) from (show s (n + 1) = p by omega) ▸ hpo)
    obtain ⟨U, hU⟩ := eventually_atTop.mp (hInf.eventually_ge_atTop (M + 1))
    let L := max U B
    have double_j (n : ℕ) (hn : L ≤ n) : s (n + 1) = 2 * (s n + 1) := by
      let j := s n + 1
      have hp : j.Prime := prime_j n (by dsimp [L] at hn; omega)
      obtain ⟨a, ha⟩ := heven n (by dsimp [L] at hn; omega)
      have hjodd : Odd j := ⟨a, by dsimp [j]; omega⟩
      have hjM : M < j := by
        have := hU n (by dsimp [L] at hn; omega)
        dsimp [j]; omega
      have ho : Odd (3 * j) := (by decide : Odd 3).mul hjodd
      have hc : candidate s n (3 * j) := by
        refine ⟨by nlinarith, fun i _ => odd_missing _ ho (by omega) i, by omega, ?_⟩
        exact hp.one_lt.trans_le
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp.pos) (Nat.dvd_gcd (show j ∣ 3 * j by exact dvd_mul_left j 3) dvd_rfl))
      have hle := (hs.2 n).2 hc
      have hgc := (hs.2 n).1.2.2.2
      have heq : (s (n + 1)).gcd j = j := by
        rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (s (n + 1)) j) with he | he
        · change 1 < (s (n + 1)).gcd j at hgc
          omega
        · exact he
      obtain ⟨w, hw⟩ : j ∣ s (n + 1) := by simpa [heq] using Nat.gcd_dvd_left (s (n + 1)) j
      have hwpos : 0 < w := by
        by_contra! hzero
        have : w = 0 := by omega
        simp [this] at hw
        exact (Nat.ne_of_gt (hpos _)) hw
      have hwmax : w ≤ 3 := by
        change s (n + 1) ≤ 3 * j at hle
        rw [hw, mul_comm 3 j] at hle
        exact Nat.le_of_mul_le_mul_left hle hp.pos
      have hnot := (hs.2 n).1.2.2.1
      interval_cases w
      · simp [j] at hw
        exact (hnot hw).elim
      · simpa [mul_comm] using hw
      · rw [mul_comm] at hw
        exact False.elim (hno (n + 1) (by dsimp [L] at hn; omega) (hw ▸ ho))
    exact no_prime_chain (fun k => s (L + k) + 1)
      (fun k => prime_j _ (by dsimp [L]; omega))
      (fun k => by
        change s (L + (k + 1)) + 1 = 2 * (s (L + k) + 1) + 1
        rw [← Nat.add_assoc, double_j _ (by omega)])
      (by
        change Odd (s L + 1)
        obtain ⟨a, ha⟩ := heven L (by dsimp [L]; omega)
        exact ⟨a, by omega⟩)
  have all_even (q : ℕ) (hq : 0 < q) (he : 2 ∣ q) : ∃ n, s n = q := by
    apply occurs_of_frequent hs hInf Nat.prime_two hq he
    intro N
    obtain ⟨n, hn, a, ha⟩ := odd_often N
    exact ⟨n, hn, ⟨a + 1, by omega⟩⟩
  by_cases hm1 : m = 1
  · exact ⟨0, hs.1.trans hm1.symm⟩
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1
  have hpd : p ∣ m := Nat.minFac_dvd m
  by_cases h2 : p = 2
  · exact all_even m hm (h2 ▸ hpd)
  apply occurs_of_frequent hs hInf hp hm hpd
  intro N
  let t := (Finset.range N).sup s
  let q := p - 1 + 2 * (p * (t + 1))
  have hpodd := hp.odd_of_ne_two h2
  obtain ⟨a, ha⟩ := hpodd
  have hqeven : 2 ∣ q := ⟨a + p * (t + 1), by dsimp [q]; omega⟩
  have hqt : t < q := by dsimp [q]; nlinarith [hp.two_le]
  obtain ⟨n, hn⟩ := all_even q (by omega) hqeven
  have hnN : N ≤ n := by
    by_contra! hlt
    have hle : s n ≤ t := Finset.le_sup (f := s) (Finset.mem_range.mpr hlt)
    omega
  refine ⟨n, hnN, ⟨1 + 2 * (t + 1), ?_⟩⟩
  rw [hn]
  dsimp [q]
  have hpe : p - 1 + 1 = p := by have := hp.two_le; omega
  rw [Nat.add_right_comm, hpe]
  ring
