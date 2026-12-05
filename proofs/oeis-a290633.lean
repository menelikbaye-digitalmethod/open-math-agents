import OMAStatements.S_oeis_a290633
import Mathlib

namespace OMA.P_oeis_a290633

open OMA.S_oeis_a290633

private noncomputable def b (n : ℕ) : ℕ := (tab n).getLastD 0

private theorem tab_length (n : ℕ) : (tab n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih, Nat.add_assoc]

private theorem b_zero : b 0 = 2 := rfl

private theorem b_succ (n : ℕ) : b (n + 1) = sInf {m | Ok (tab n) m} := by
  simp [b, tab]

private theorem tab_get (n i : ℕ) (h : i ≤ n) : (tab n).getD i 0 = b i := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    rw [tab]
    by_cases hi : i ≤ n
    · rw [List.getD_append _ _ _ _ (by rw [tab_length]; omega)]
      exact ih hi
    · have hi' : i = n + 1 := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by rw [tab_length])]
      simp [tab_length, b_succ]

private def Adj (x y : ℕ) : Prop := 1 < Nat.gcd x y

private theorem adj_symm {x y : ℕ} (h : Adj x y) : Adj y x := by
  simpa [Adj, Nat.gcd_comm] using h

private theorem adj_of_dvd {p x y : ℕ} (hp : 1 < p) (hx : p ∣ x) (hy : p ∣ y)
    (hx0 : 0 < x) : Adj x y := by
  have hg := Nat.gcd_pos_of_pos_left y hx0
  exact hp.trans_le (Nat.le_of_dvd hg (Nat.dvd_gcd hx hy))

private theorem ok_nonempty (n : ℕ) (h : 1 < b n) : {m | Ok (tab n) m}.Nonempty := by
  let l := tab n
  let m := (l.sum + 2) * b n
  have hm : l.sum < m := by
    have hh : l.sum + 2 ≤ m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hget (i : ℕ) : l.getD i 0 ≤ l.sum := by
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact List.le_sum_of_mem (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _
  refine ⟨m, by
    change 1 ≤ m ∧ Adj (b n) m ∧ (2 ≤ l.length → m ≠ l.getD (l.length - 2) 0) ∧ _
    refine ⟨by omega, adj_of_dvd h (dvd_refl _) (dvd_mul_left _ _) (by omega), ?_, ?_⟩
    · intro _ he
      have hh := hget (l.length - 2)
      omega
    · intro i _ he
      have he' := congrArg Prod.snd he
      have hh := hget (i + 1)
      change l.getD (i + 1) 0 = m at he'
      omega⟩

private theorem b_large (n : ℕ) : 1 < b n := by
  induction n with
  | zero => norm_num [b_zero]
  | succ n ih =>
    have h : Ok (tab n) (b (n + 1)) := by
      rw [b_succ]
      exact Nat.sInf_mem (ok_nonempty n ih)
    have hg : 1 < Nat.gcd (b n) (b (n + 1)) := h.2.1
    exact hg.trans_le (Nat.gcd_le_right _ (by have := h.1; omega))

private theorem step_ok (n : ℕ) : Ok (tab n) (b (n + 1)) := by
  rw [b_succ]
  exact Nat.sInf_mem (ok_nonempty n (b_large n))

private theorem step_adj (n : ℕ) : Adj (b n) (b (n + 1)) := (step_ok n).2.1

private theorem no_backtrack (n : ℕ) : b (n + 2) ≠ b n := by
  have h := (step_ok (n + 1)).2.2.1 (by rw [tab_length]; omega)
  rw [show (tab (n + 1)).length - 2 = n by rw [tab_length]; omega,
    tab_get _ _ (by omega)] at h
  exact h

private theorem edge_injective : Function.Injective (fun i => (b i, b (i + 1))) := by
  have hlt (i j : ℕ) (hij : i < j) : (b i, b (i + 1)) ≠ (b j, b (j + 1)) := by
    have h := (step_ok j).2.2.2 i (by rw [tab_length]; omega)
    rw [tab_get _ _ (by omega), tab_get _ _ (by omega)] at h
    exact h
  intro i j h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact (hlt i j h' h).elim
  · exact h'
  · exact (hlt j i h' h.symm).elim

private theorem greedy {n m : ℕ} (hm : 1 ≤ m) (hadj : Adj (b n) m)
    (hprev : ∀ i, i + 1 = n → b i ≠ m)
    (hnew : ∀ i < n, (b i, b (i + 1)) ≠ (b n, m)) : b (n + 1) ≤ m := by
  rw [b_succ]
  apply Nat.sInf_le
  change 1 ≤ m ∧ Adj (b n) m ∧ _ ∧ _
  refine ⟨hm, hadj, ?_, ?_⟩
  · rw [tab_length]
    intro hn
    rw [tab_get _ _ (by omega)]
    exact (hprev (n + 1 - 2) (by omega)).symm
  · intro i hi
    have hit : i < n := by rw [tab_length] at hi; omega
    rw [tab_get _ _ (by omega), tab_get _ _ (by omega)]
    exact hnew i hit

private def Recurs (x : ℕ) : Prop := ∀ N, ∃ n, N ≤ n ∧ b n = x

private theorem absent_tail {x : ℕ} (h : ¬ Recurs x) :
    ∃ N, ∀ n ≥ N, b n ≠ x := by
  simpa [Recurs] using h

private theorem joint_tail {P : ℕ → ℕ → Prop} (B : ℕ)
    (h : ∀ x ≤ B, ∃ N, ∀ n ≥ N, P x n) :
    ∃ N, ∀ n ≥ N, ∀ x ≤ B, P x n := by
  induction B with
  | zero =>
    obtain ⟨N, hN⟩ := h 0 (by omega)
    exact ⟨N, fun n hn x hx => by simpa [Nat.eq_zero_of_le_zero hx] using hN n hn⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih fun x hx => h x (by omega)
    obtain ⟨M, hM⟩ := h (B + 1) (by omega)
    refine ⟨max N M, fun n hn x hx => ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact hM n (le_trans (le_max_right _ _) hn)
    · exact hN n (le_trans (le_max_left _ _) hn) x (by omega)

private theorem avoid_edge (x y : ℕ) :
    ∃ N, ∀ n ≥ N, ¬ (b n = x ∧ b (n + 1) = y) := by
  by_cases h : ∃ n, b n = x ∧ b (n + 1) = y
  · obtain ⟨n, hn, hn'⟩ := h
    refine ⟨n + 1, fun i hi hi' => ?_⟩
    have hij := edge_injective (show (b i, b (i + 1)) = (b n, b (n + 1)) by
      rw [hn, hn', hi'.1, hi'.2])
    omega
  · exact ⟨0, fun n _ hn => h ⟨n, hn⟩⟩

private theorem avoid_small_exits (x B : ℕ) :
    ∃ N, ∀ n ≥ N, b n = x → B < b (n + 1) := by
  obtain ⟨N, hN⟩ := joint_tail B (fun y _ => avoid_edge x y)
  refine ⟨N, fun n hn hnx => ?_⟩
  by_contra! hle
  exact hN n hn _ hle ⟨hnx, rfl⟩

/-- Only finitely many departures from a fixed value can have destination at
most y. If an edge to y is unused, every sufficiently late visit to the
source would have such a departure. -/
private theorem edge_of_recurs {x y : ℕ} (hx : Recurs x) (hy : 1 ≤ y) (hxy : Adj x y) :
    ∃ n, b n = x ∧ b (n + 1) = y := by
  by_contra hn
  obtain ⟨N, hN⟩ := avoid_small_exits x y
  obtain ⟨M, hM⟩ := avoid_edge y x
  obtain ⟨n, hbound, hnx⟩ := hx (N + M + 1)
  have hw : b (n + 1) ≤ y := greedy hy (hnx ▸ hxy)
    (fun i hi he => hM i (by omega) ⟨he, by rwa [hi]⟩)
    (fun i _ he => by
      rw [hnx] at he
      exact hn ⟨i, congrArg Prod.fst he, congrArg Prod.snd he⟩)
  exact (hN n (by omega) hnx).not_ge hw

private theorem prefix_bound (N : ℕ) : ∃ B, ∀ n < N, b n ≤ B := by
  refine ⟨∑ i ∈ Finset.range N, b i, fun n hn => ?_⟩
  exact Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)

private theorem unbounded (B : ℕ) : ∃ n, B < b n := by
  by_contra! h
  obtain ⟨N, hN⟩ := joint_tail B (fun x _ => avoid_small_exits x B)
  exact (hN N le_rfl _ (h N) rfl).not_ge (h (N + 1))

private theorem first_index {x : ℕ} (h : ∃ n, b n = x) :
    ∃ n, b n = x ∧ ∀ i < n, b i ≠ x := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hi => Nat.find_min h hi⟩

private theorem first_minFac {n : ℕ}
    (hfirst : ∀ i < n, b i ≠ b n)
    (hprev : ∀ i, i + 1 = n → b i ≠ (b n).minFac) :
    b (n + 1) = (b n).minFac := by
  have hb := b_large n
  have hp := Nat.minFac_prime (show b n ≠ 1 by omega)
  have hd := Nat.minFac_dvd (b n)
  have hle := greedy (m := (b n).minFac) (by have := hp.two_le; omega)
    (adj_of_dvd (by have := hp.two_le; omega) hd (dvd_refl _) (by omega)) hprev
    (fun i hi he => hfirst i hi (congrArg Prod.fst he))
  have hg : 1 < Nat.gcd (b n) (b (n + 1)) := step_adj n
  have hr := Nat.gcd_le_right (b n) (show 0 < b (n + 1) by have := b_large (n + 1); omega)
  have hmin := Nat.minFac_le_of_dvd (by omega : 2 ≤ Nat.gcd (b n) (b (n + 1)))
    (Nat.gcd_dvd_left (b n) (b (n + 1)))
  exact le_antisymm hle (hmin.trans hr)

private theorem dvd_of_adj_prime {p w : ℕ} (hp : p.Prime) (h : Adj p w) : p ∣ w := by
  have he := (Nat.dvd_prime_two_le hp (show 2 ≤ Nat.gcd p w from h)).mp (Nat.gcd_dvd_left p w)
  rw [← he]
  exact Nat.gcd_dvd_right p w

private theorem twice_le_of_dvd {p w : ℕ} (hw : 0 < w) (h : p ∣ w) (hne : w ≠ p) : 2 * p ≤ w := by
  obtain ⟨j, rfl⟩ := h
  have hj : 2 ≤ j := by
    by_contra! hj
    interval_cases j <;> simp_all
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hj

private theorem first_prime_even {n p : ℕ} (hp : p.Prime)
    (hn : b n = p) (hfirst : ∀ i < n, b i ≠ p) : 2 ∣ b (n + 2) := by
  have hp' := hp.two_le
  have hpp : b (n + 1) = p := by
    rw [← Nat.Prime.minFac_eq hp, ← hn]
    apply first_minFac
    · simpa [hn] using hfirst
    · intro i hi
      rw [hn, hp.minFac_eq]
      exact hfirst i (by omega)
  have hupper : b (n + 2) ≤ 2 * p := by
    apply greedy (n := n + 1) (m := 2 * p)
    · omega
    · rw [hpp]
      exact adj_of_dvd (by omega) (dvd_refl _) (dvd_mul_left _ _) (by omega)
    · intro i hi
      have hie : i = n := by omega
      subst i
      omega
    · intro i hi he
      have hi' : i ≤ n := by omega
      rcases eq_or_lt_of_le hi' with heq | hlt
      · subst i
        have h := congrArg Prod.snd he
        change b (n + 1) = 2 * p at h
        omega
      · exact hfirst i hlt ((congrArg Prod.fst he).trans hpp)
  have hlow : 2 * p ≤ b (n + 2) := by
    apply twice_le_of_dvd (show 0 < b (n + 2) by have := b_large (n + 2); omega)
    · exact dvd_of_adj_prime hp (hpp ▸ step_adj (n + 1))
    · simpa [hn] using no_backtrack n
  rw [le_antisymm hupper hlow]
  exact dvd_mul_right _ _

/-- If 2 stops appearing, eventually there are no even terms. The first
visit to a prime forces an even term two steps later, so eventually
there are no primes either. A new value contradicts this because one of
its immediate neighbors is its least prime factor. -/
private theorem recurs_two : Recurs 2 := by
  by_contra h
  obtain ⟨K, hK⟩ := absent_tail h
  obtain ⟨B, hB⟩ := prefix_bound (K + 2)
  have even_bounded : ∀ n, 2 ∣ b n → b n ≤ B := by
    intro n he
    obtain ⟨j, hj, hfirst⟩ := first_index (x := b n) ⟨n, rfl⟩
    by_contra! hbig
    have hj' : K + 2 ≤ j := by
      by_contra! hj'
      exact hbig.not_ge (hj ▸ hB j hj')
    have hz : 2 ∣ b j := hj ▸ he
    have hle : b (j + 1) ≤ 2 := greedy (by norm_num)
      (adj_of_dvd (by norm_num) hz (dvd_refl _) (by have := b_large j; omega))
      (fun i hi => hK i (by omega))
      (fun i hi hpair => hfirst i hi ((congrArg Prod.fst hpair).trans hj))
    have hEq : b (j + 1) = 2 := by have := b_large (j + 1); omega
    exact hK (j + 1) (by omega) hEq
  have not_recurs_of_even_neighbor {p : ℕ} (hp : 1 < p) : ¬ Recurs p := by
    intro hrec
    have hE : Adj p (2 * (B + 1) * p) :=
      adj_of_dvd hp (dvd_refl _) (dvd_mul_left _ _) (by omega)
    have hBig : B < 2 * (B + 1) * p := by nlinarith
    obtain ⟨n, _, hn⟩ := edge_of_recurs hrec (by omega) hE
    have hD : 2 ∣ b (n + 1) := by
      rw [hn, Nat.mul_assoc]
      exact dvd_mul_right _ _
    exact hBig.not_ge (hn ▸ even_bounded (n + 1) hD)
  obtain ⟨M, hM⟩ := joint_tail B (P := fun x n => 2 ∣ x → b n ≠ x) (by
    intro x hx
    by_cases hdiv : 2 ∣ x
    · by_cases hl : 1 < x
      · obtain ⟨M, hM⟩ := absent_tail (not_recurs_of_even_neighbor hl)
        exact ⟨M, fun n hn _ => hM n hn⟩
      · exact ⟨0, fun n _ _ heq => by have := b_large n; omega⟩
    · exact ⟨0, fun _ _ hd => (hdiv hd).elim⟩)
  have no_even (n : ℕ) (hn : M ≤ n) : ¬ 2 ∣ b n := by
    intro he
    exact hM n hn _ (even_bounded n he) he rfl
  obtain ⟨C, hC⟩ := prefix_bound M
  have prime_bounded (n : ℕ) (hp : (b n).Prime) : b n ≤ C := by
    obtain ⟨i, hi, hi'⟩ := first_index (x := b n) ⟨n, rfl⟩
    have hit : i < M := by
      by_contra! h
      exact no_even (i + 2) (by omega) (first_prime_even hp hi hi')
    exact hi ▸ hC i hit
  obtain ⟨L, hL⟩ := joint_tail C (P := fun x n => x.Prime → b n ≠ x) (by
    intro x hx
    by_cases hp : x.Prime
    · obtain ⟨L, hL⟩ := absent_tail (not_recurs_of_even_neighbor (p := x) (by have := hp.two_le; omega))
      exact ⟨L, fun n hn _ => hL n hn⟩
    · exact ⟨0, fun _ _ h => (hp h).elim⟩)
  have no_prime (n : ℕ) (hn : L ≤ n) : ¬ (b n).Prime := by
    intro hp
    exact hL n hn _ (prime_bounded n hp) hp rfl
  obtain ⟨D, hD⟩ := prefix_bound (L + 1)
  obtain ⟨n, hn⟩ := unbounded D
  obtain ⟨j, hj, hfirst⟩ := first_index (x := b n) ⟨n, rfl⟩
  have hj' : L + 1 ≤ j := by
    by_contra! ht
    exact hn.not_ge (hj ▸ hD j ht)
  have hp := Nat.minFac_prime (show b j ≠ 1 by have := b_large j; omega)
  have hf : b (j + 1) = (b j).minFac := first_minFac
    (by simpa [hj] using hfirst)
    (fun i hi he => no_prime i (by omega) (he ▸ hp))
  exact no_prime (j + 1) (by omega) (hf ▸ hp)

/-- Choose a smaller prime q with p < 2q. An arrival from q at a large
number with prime factors q and p can leave for p, and every smaller
departure would backtrack to q. -/
private theorem recurs_prime (p : ℕ) (hp : p.Prime) : Recurs p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h2 : p = 2
    · simpa [h2] using recurs_two
    have hp2 := hp.two_le
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left h2)
    obtain ⟨q, hq, hqsmall, hqbig⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (p / 2) (by omega)
    have hqlt : q < p := by omega
    have hq2 : p < 2 * q := by omega
    have hqr := ih q hqlt hq
    intro N
    obtain ⟨B, hB⟩ := prefix_bound N
    let z := q * p ^ Nat.clog p (B + 2)
    have hz : B < z := by
      have hpow := Nat.le_pow_clog (show 1 < p by omega) (B + 2)
      have hal := Nat.le_mul_of_pos_left (p ^ Nat.clog p (B + 2)) hq.pos
      omega
    have hpq : Adj q z :=
      adj_of_dvd (by have := hq.two_le; omega) (dvd_refl _) (dvd_mul_right _ _) hq.pos
    obtain ⟨i, hi, hi'⟩ := edge_of_recurs hqr (by omega) hpq
    have hish : N ≤ i + 1 := by
      by_contra! h
      exact hz.not_ge (hi' ▸ hB (i + 1) h)
    have hpz : p ∣ z := by
      have hpw : Nat.clog p (B + 2) ≠ 0 := by
        intro h
        have hh := Nat.le_pow_clog (show 1 < p by omega) (B + 2)
        simp [h] at hh
      exact dvd_mul_of_dvd_right (dvd_pow_self p hpw) q
    by_cases hedge : ∃ j, b j = z ∧ b (j + 1) = p
    · obtain ⟨j, hj, hj'⟩ := hedge
      refine ⟨j + 1, ?_, hj'⟩
      by_contra! h
      exact hz.not_ge (hj ▸ hB j (by omega))
    · have hupper : b (i + 2) ≤ p := by
        apply greedy (n := i + 1) (m := p) (by omega)
        · rw [hi']
          exact adj_of_dvd (by omega) hpz (dvd_refl _) (by omega)
        · intro j hj
          have he : j = i := by omega
          subst j
          omega
        · intro j _ he
          exact hedge ⟨j, (congrArg Prod.fst he).trans hi', congrArg Prod.snd he⟩
      have hlow : p ≤ b (i + 2) := by
        have hg : 1 < Nat.gcd z (b (i + 2)) := hi' ▸ step_adj (i + 1)
        let r := (Nat.gcd z (b (i + 2))).minFac
        have hr : r.Prime := Nat.minFac_prime (by omega)
        have hrg : r ∣ Nat.gcd z (b (i + 2)) := Nat.minFac_dvd _
        have hrz := hrg.trans (Nat.gcd_dvd_left z (b (i + 2)))
        have hrw := hrg.trans (Nat.gcd_dvd_right z (b (i + 2)))
        have hw := b_large (i + 2)
        rcases hr.dvd_mul.mp hrz with hq' | hp'
        · have he := (Nat.dvd_prime_two_le hq hr.two_le).mp hq'
          have hd : q ∣ b (i + 2) := he ▸ hrw
          have hne : b (i + 2) ≠ q := hi ▸ no_backtrack i
          exact (le_of_lt hq2).trans (twice_le_of_dvd (by omega) hd hne)
        · have he := (Nat.dvd_prime_two_le hp hr.two_le).mp (hr.dvd_of_dvd_pow hp')
          exact Nat.le_of_dvd (by omega) (he ▸ hrw)
      exact ⟨i + 2, by omega, le_antisymm hupper hlow⟩

/-- Each neighbor below a nonrecurring vertex consumes one arrival and one
departure at a large common multiple. A larger recurring prime supplies an
additional arrival, contradicting the finite bound on departures. -/
private theorem recurs_of_large {x : ℕ} (hx : 1 < x) : Recurs x := by
  classical
  by_contra hrec
  obtain ⟨K, hK⟩ := joint_tail x (P := fun y n => ¬ Recurs y → b n ≠ y) (by
    intro y hy
    by_cases h : Recurs y
    · exact ⟨0, fun _ _ hn => (hn h).elim⟩
    · obtain ⟨N, hN⟩ := absent_tail h
      exact ⟨N, fun n hn _ => hN n hn⟩)
  obtain ⟨B, hB⟩ := prefix_bound (K + 2)
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + x + 1)
  have hpx : x < p := by omega
  let z := p * x
  have hz0 : 0 < z := Nat.mul_pos hp.pos (by omega)
  have hz : B < z := by
    have h := Nat.le_mul_of_pos_right p (show 0 < x by omega)
    omega
  have late (n : ℕ) (hn : b n = z) : K + 2 ≤ n := by
    by_contra! h
    exact hz.not_ge (hn ▸ hB n h)
  have exit_lt (n : ℕ) (hn : b n = z) : b (n + 1) < x := by
    have hl := late n hn
    have hle := greedy (n := n) (m := x) (by omega)
      (by rw [hn]; exact adj_of_dvd hx (dvd_mul_left _ _) (dvd_refl _) hz0)
      (fun i hi => hK i (by omega) x le_rfl hrec)
      (fun i _ he => by
        have hi := late i ((congrArg Prod.fst he).trans hn)
        exact hK (i + 1) (by omega) x le_rfl hrec (congrArg Prod.snd he))
    exact lt_of_le_of_ne hle (hK (n + 1) (by omega) x le_rfl hrec)
  let S : Finset ℕ := (Finset.range x).filter fun y => Recurs y ∧ Adj z y
  have hpS : p ∉ S := by
    intro h
    have hp' := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    omega
  have enterExists (y : ℕ) (hy : y ∈ insert p S) : ∃ i, b i = y ∧ b (i + 1) = z := by
    apply Finset.mem_insert.mp at hy
    rcases hy with he | hy
    · subst y
      apply edge_of_recurs (recurs_prime p hp) (by omega)
      exact adj_of_dvd (by have := hp.two_le; omega) (dvd_refl _) (dvd_mul_right _ _) hp.pos
    · have hy' := (Finset.mem_filter.mp hy).2
      exact edge_of_recurs hy'.1 (by omega) (adj_symm hy'.2)
  let enter (y : ℕ) : ℕ := if h : ∃ i, b i = y ∧ b (i + 1) = z then h.choose else 0
  have enter_spec (y : ℕ) (hy : y ∈ insert p S) :
      b (enter y) = y ∧ b (enter y + 1) = z := by
    unfold enter
    rw [dif_pos (enterExists y hy)]
    exact (enterExists y hy).choose_spec
  let exit (y : ℕ) : ℕ := b (enter y + 1 + 1)
  have maps_to : Set.MapsTo exit (↑(insert p S) : Set ℕ) (↑S : Set ℕ) := by
    intro y hy
    have hentry := (enter_spec y hy).2
    have hlt := exit_lt (enter y + 1) hentry
    have hrec' : Recurs (exit y) := by
      by_contra h
      exact hK (enter y + 1 + 1) (by have := late (enter y + 1) hentry; omega)
        (exit y) (by exact le_of_lt hlt) h rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hrec', hentry ▸ step_adj (enter y + 1)⟩
  have inj_on : Set.InjOn exit (↑(insert p S) : Set ℕ) := by
    intro y hy w hw he
    have hi : enter y + 1 = enter w + 1 := edge_injective (by
      change (b (enter y + 1), exit y) = (b (enter w + 1), exit w)
      rw [(enter_spec y hy).2, (enter_spec w hw).2, he])
    have hi' : enter y = enter w := by omega
    exact (enter_spec y hy).1.symm.trans ((congrArg b hi').trans (enter_spec w hw).1)
  have hc := Finset.card_le_card_of_injOn exit maps_to inj_on
  rw [Finset.card_insert_of_notMem hpS] at hc
  omega

theorem result (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : 1 < Nat.gcd x y) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = x ∧ a (n + 1) = y := by
  have hx' : 1 < x := by
    have hg := Nat.gcd_le_left y (show 0 < x by omega)
    omega
  obtain ⟨i, hi, hi'⟩ := edge_of_recurs (recurs_of_large hx') hy hxy
  refine ⟨i + 1, by omega, ?_, ?_⟩
  · change (tab (i + 1)).getD (i + 1 - 1) 0 = x
    rw [Nat.add_sub_cancel, tab_get _ _ (by omega)]
    exact hi
  · change (tab (i + 1 + 1)).getD (i + 1 + 1 - 1) 0 = y
    rw [Nat.add_sub_cancel, tab_get _ _ (by omega)]
    exact hi'

end OMA.P_oeis_a290633

theorem OMA.solution : type_of% @OMA.S_oeis_a290633.main := by
  exact OMA.P_oeis_a290633.result
