import OMAStatements.S_oeis_a375564

namespace OMA.S_oeis_a375564

open Filter

private noncomputable def last (n : ℕ) : ℕ := (tab n).getLastD 0

private theorem last_zero : last 0 = 2 := rfl

private theorem last_succ (n : ℕ) :
    last (n + 1) = sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m} := by
  simp [last, tab]

private theorem tab_snoc (n : ℕ) : tab (n + 1) = tab n ++ [last (n + 1)] := by
  rw [last_succ, tab]

private theorem tab_length (n : ℕ) : (tab n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tab_snoc]; simp [ih]

private theorem tab_mem {m n : ℕ} :
    m ∈ tab n ↔ m = 1 ∨ ∃ k ≤ n, last k = m := by
  induction n with
  | zero => simp [tab, last_zero, eq_comm]
  | succ n ih =>
    simp only [tab_snoc, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro ((h | ⟨k, hk, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, h⟩
      · exact Or.inr ⟨n + 1, le_rfl, h.symm⟩
    · rintro (h | ⟨k, hk, h⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hkn : k ≤ n
        · exact Or.inl (Or.inr ⟨k, hkn, h⟩)
        · have : k = n + 1 := by omega
          exact Or.inr (this ▸ h).symm

private theorem shared {p x m : ℕ} (hp : 1 < p) (hx : p ∣ x) (hm : p ∣ m)
    (hm0 : 0 < m) : 1 < x.gcd m :=
  lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hm0) (Nat.dvd_gcd hx hm))

private theorem list_bound (l : List ℕ) : ∃ b, ∀ m ∈ l, m ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max x b, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_max_left ..
    · exact (hb m hm).trans (le_max_right ..)

private theorem next_spec (n : ℕ) (hn : 2 ≤ last n) :
    1 ≤ last (n + 1) ∧ last (n + 1) ∉ tab n ∧ Ok (tab n) (last (n + 1)) := by
  obtain ⟨b, hb⟩ := list_bound (tab n)
  have hx : b < last n * (b + 1) := by nlinarith
  have fresh {m : ℕ} (hm : b < m) : m ∉ tab n := fun h => (not_le_of_gt hm) (hb m h)
  rw [last_succ]
  refine Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m}) ?_
  by_cases hp : (last n).Prime
  · refine ⟨last n * (b + 1) + 1, by omega, fresh (by omega), ?_⟩
    change (if (last n).Prime then (last n).Coprime _ else 1 < (last n).gcd _)
    rw [if_pos hp, hp.coprime_iff_not_dvd, ← Nat.dvd_add_iff_right (Nat.dvd_mul_right ..)]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · refine ⟨last n * (b + 1), by omega, fresh hx, ?_⟩
    change (if (last n).Prime then (last n).Coprime _ else 1 < (last n).gcd _)
    rw [if_neg hp]
    exact shared (by omega) (dvd_refl _) (Nat.dvd_mul_right ..) (by omega)

private theorem last_ge (n : ℕ) : 2 ≤ last n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hpos, hfresh, _⟩ := next_spec n ih
    by_contra! h
    exact hfresh (tab_mem.mpr (Or.inl (by omega)))

private theorem last_injective : Function.Injective last := by
  suffices h : ∀ i j, i < j → last i ≠ last j by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (h i j hij he).elim
    · exact hij
    · exact (h j i hij he.symm).elim
  intro i j hij he
  cases j with
  | zero => omega
  | succ j =>
    exact (next_spec j (last_ge j)).2.1 (tab_mem.mpr (Or.inr ⟨i, by omega, he⟩))

private theorem greedy {n m : ℕ} (hm : 1 ≤ m) (hf : m ∉ tab n) (ho : Ok (tab n) m) :
    last (n + 1) ≤ m := by
  rw [last_succ]
  exact Nat.sInf_le (show m ∈ {m : ℕ | 1 ≤ m ∧ m ∉ tab n ∧ Ok (tab n) m} from
    ⟨hm, hf, ho⟩)

private theorem last_tendsto : Tendsto last atTop atTop := last_injective.nat_tendsto_atTop

private theorem unavailable {m : ℕ} (hm : 1 < m) (h : ∀ n, last n ≠ m) :
    ∀ᶠ n in atTop, ¬ Ok (tab n) m := by
  have ht : Tendsto (fun n : ℕ => last (n + 1)) atTop atTop :=
    last_tendsto.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  filter_upwards [ht.eventually_gt_atTop m] with n hn ho
  refine (not_le_of_gt hn) (greedy (by omega) ?_ ho)
  intro hmem
  rcases tab_mem.mp hmem with he | ⟨k, _, he⟩
  · omega
  · exact h k he

private theorem eventually_no_prime {m : ℕ} (hm : 1 < m) (h : ∀ n, last n ≠ m) :
    ∀ᶠ n in atTop, ¬ (last n).Prime := by
  filter_upwards [unavailable hm h, last_tendsto.eventually_gt_atTop m] with n hn hb hp
  apply hn
  change (if (last n).Prime then (last n).Coprime _ else 1 < (last n).gcd _)
  rw [if_pos hp, hp.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hb

private theorem eventually_no_dvd {p m : ℕ} (hp : 1 < p) (hm : 1 < m) (hd : p ∣ m)
    (h : ∀ n, last n ≠ m) : ∀ᶠ n in atTop, ¬ p ∣ last n := by
  filter_upwards [unavailable hm h, eventually_no_prime hm h] with n hn hnp hpn
  apply hn
  change (if (last n).Prime then (last n).Coprime _ else 1 < (last n).gcd _)
  rw [if_neg hnp]
  exact shared hp hpn hd (by omega)

private theorem bounded_multiples {p : ℕ} (h : ∀ᶠ n in atTop, ¬ p ∣ last n) :
    ∃ b, ∀ n, p ∣ last n → last n ≤ b := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨b, hb⟩ := list_bound (tab N)
  refine ⟨b, fun n hn => hb _ (tab_mem.mpr (Or.inr ⟨n, ?_, rfl⟩))⟩
  by_contra! hnN
  exact hN n (by omega) hn

private theorem last_surjective {m : ℕ} (hm : 1 < m) : ∃ n, last n = m := by
  by_contra! h
  have hprime := eventually_no_prime hm h
  obtain ⟨b, hb⟩ := bounded_multiples (eventually_no_dvd hm hm (dvd_refl m) h)
  -- A sufficiently large common multiple of m and p is missing for each p > 1.
  have hdiv (p : ℕ) (hp : 1 < p) : ∀ᶠ n in atTop, ¬ p ∣ last n := by
    let c := m * p * (b + 1)
    have hmp : 2 ≤ m * p := by nlinarith
    have hc' : 2 * (b + 1) ≤ c := Nat.mul_le_mul_right _ hmp
    have hc : b < c := by omega
    have hc1 : 1 < c := by omega
    have hmc : m ∣ c := (Nat.dvd_mul_right m p).trans (Nat.dvd_mul_right ..)
    have hpc : p ∣ c := (Nat.dvd_mul_left p m).trans (Nat.dvd_mul_right ..)
    refine eventually_no_dvd hp hc1 hpc (fun n he => ?_)
    exact (not_le_of_gt hc) (he ▸ hb n (he.symm ▸ hmc))
  obtain ⟨B, hB⟩ := bounded_multiples (hdiv 2 (by decide))
  have hlarge : ∀ᶠ n in atTop, B < (last n).minFac := by
    have hs : ∀ᶠ n in atTop, ∀ p ∈ Finset.Icc 2 B, ¬ p ∣ last n :=
      (eventually_all_finset _).mpr fun p hp => hdiv p (by
        have := (Finset.mem_Icc.mp hp).1
        omega)
    filter_upwards [hs] with n hn
    by_contra! hle
    have hp := Nat.minFac_prime (show last n ≠ 1 by have := last_ge n; omega)
    exact hn _ (Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩) (Nat.minFac_dvd _)
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  obtain ⟨n, hn, hnext, hpB⟩ :=
    (hprime.and ((hshift.eventually (hprime.and (hdiv 2 (by decide)))).and hlarge)).exists
  let p := (last n).minFac
  have hp : p.Prime := Nat.minFac_prime (show last n ≠ 1 by have := last_ge n; omega)
  have hp2 := hp.two_le
  have hfresh : 2 * p ∉ tab n := by
    intro hf
    rcases tab_mem.mp hf with he | ⟨k, _, hk⟩
    · omega
    · have hle := hB k (hk.symm ▸ Nat.dvd_mul_right 2 p)
      change B < p at hpB
      omega
  have hle : last (n + 1) ≤ 2 * p := by
    refine greedy (by omega) hfresh ?_
    change (if (last n).Prime then (last n).Coprime _ else 1 < (last n).gcd _)
    rw [if_neg hn]
    exact shared (by omega) (Nat.minFac_dvd _) (Nat.dvd_mul_left p 2) (by omega)
  have hg := (next_spec n (last_ge n)).2.2
  change (if (last n).Prime then (last n).Coprime _ else 1 < (last n).gcd _) at hg
  rw [if_neg hn] at hg
  -- A common prime divisor is at least p, so the successor is prime or even.
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show _ ≠ 1 from ne_of_gt hg)
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqd.trans (Nat.gcd_dvd_left ..))
  obtain ⟨k, hk⟩ := hqd.trans (Nat.gcd_dvd_right (last n) (last (n + 1)))
  have hk0 : k ≠ 0 := by
    intro h0
    have := last_ge (n + 1)
    simp [h0] at hk
    omega
  have hk2 : k ≤ 2 := by nlinarith
  interval_cases k
  · contradiction
  · exact hnext.1 (by simpa [hk] using hq)
  · exact hnext.2 ⟨q, by simpa [Nat.mul_comm] using hk⟩

private theorem getD_last (n : ℕ) : (tab n).getD (n + 1) 0 = last n := by
  cases n with
  | zero => rfl
  | succ n =>
    show (tab (n + 1)).getD (n + 2) 0 = last (n + 1)
    rw [tab_snoc, List.getD_append_right _ _ _ _ (by rw [tab_length]), tab_length]
    simp

private theorem a_one : a 1 = 1 := rfl

private theorem a_add_two (n : ℕ) : a (n + 2) = last n := by
  change (tab (n + 1)).getD (n + 1) 0 = last n
  rw [tab_snoc, List.getD_append _ _ _ _ (by rw [tab_length]; omega), getD_last]

end OMA.S_oeis_a375564

open OMA.S_oeis_a375564 in
theorem OMA.solution : type_of% @OMA.S_oeis_a375564.main := by
  constructor
  · intro i j hi hj h
    have split (k : ℕ) (hk : 1 ≤ k) : k = 1 ∨ ∃ l, k = l + 2 := by
      by_cases he : k = 1
      · exact Or.inl he
      · exact Or.inr ⟨k - 2, by omega⟩
    rcases split i hi with rfl | ⟨i, rfl⟩ <;> rcases split j hj with rfl | ⟨j, rfl⟩
    · rfl
    · rw [a_one, a_add_two] at h
      have := last_ge j
      omega
    · rw [a_one, a_add_two] at h
      have := last_ge i
      omega
    · rw [a_add_two, a_add_two] at h
      rw [last_injective h]
  · intro m hm
    by_cases he : m = 1
    · exact ⟨1, le_rfl, a_one.trans he.symm⟩
    · obtain ⟨n, hn⟩ := last_surjective (show 1 < m by omega)
      exact ⟨n + 2, by omega, (a_add_two n).trans hn⟩
