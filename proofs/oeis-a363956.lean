import OMAStatements.S_oeis_a363956

namespace OmegaProof

open OMA.S_oeis_a363956

/-- The prime requested after the `n`-th term. -/
noncomputable def req (n : ℕ) : ℕ := Nat.nth Nat.Prime ((a n).primeFactors.card - 1)

theorem req_prime (n : ℕ) : (req n).Prime := Nat.prime_nth_prime _

def Sset (n : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧ req (n - 1) ∣ x}

theorem a_small (n : ℕ) (h : n ≤ 2) : a n = n := by
  rw [a]
  rw [dif_pos h]

theorem a_def (n : ℕ) (h : 3 ≤ n) : a n = sInf (Sset n) := by
  rw [a]
  rw [dif_neg (by omega)]
  rfl

theorem le_sum (N i : ℕ) (hi : i < N) : a i ≤ ∑ t ∈ Finset.range N, a t :=
  Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

theorem a_mem (n : ℕ) (h : 3 ≤ n) : a n ∈ Sset n := by
  rw [a_def n h]
  apply Nat.sInf_mem
  refine ⟨req (n - 1) * ((∑ t ∈ Finset.range n, a t) + 1),
    Nat.mul_pos (req_prime _).pos (by omega), ?_, Dvd.intro _ rfl⟩
  intro i _ hi
  have h1 := le_sum n i i.isLt
  have h2 : 1 * ((∑ t ∈ Finset.range n, a t) + 1)
      ≤ req (n - 1) * ((∑ t ∈ Finset.range n, a t) + 1) :=
    Nat.mul_le_mul_right _ (req_prime _).pos
  omega

theorem a_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [a_small n (by omega)]
    exact hn
  · exact (a_mem n h).1

theorem a_ne {i n : ℕ} (hi : 0 < i) (h : i < n) : a i ≠ a n := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · rw [a_small n (by omega), a_small i (by omega)]
    omega
  · exact (a_mem n h3).2.1 ⟨i, h⟩ hi

theorem a_inj (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne hi h1 h
  · exact a_ne hj h1 h.symm

theorem a_dvd (n : ℕ) (h : 2 ≤ n) : req n ∣ a (n + 1) := by
  have := (a_mem (n + 1) (by omega)).2.2
  simpa using this

theorem a_min (n x : ℕ) (h : 2 ≤ n) (hx : 0 < x) (hnew : ∀ i, 0 < i → i ≤ n → a i ≠ x)
    (hd : req n ∣ x) : a (n + 1) ≤ x := by
  rw [a_def (n + 1) (by omega)]
  apply Nat.sInf_le
  refine ⟨hx, fun i hi => hnew i hi (by have := i.isLt; omega), ?_⟩
  simpa using hd

/-- If a prime is requested infinitely often, every positive multiple of it occurs. -/
theorem propagate (q : ℕ) (hinf : ∀ N, ∃ n, N ≤ n ∧ req n = q)
    (v : ℕ) (hv : 0 < v) (hqv : q ∣ v) : ∃ n, 0 < n ∧ a n = v := by
  by_contra hcon
  push Not at hcon
  have hS : {n | 2 ≤ n ∧ req n = q}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, hd⟩ := hinf (B + 2)
    have := hB (show n ∈ {n | 2 ≤ n ∧ req n = q} from ⟨by omega, hd⟩)
    omega
  have hinj : Set.InjOn (fun n => a (n + 1)) {n | 2 ≤ n ∧ req n = q} := by
    intro i _ j _ hij
    have := a_inj (i + 1) (j + 1) (by omega) (by omega) hij
    omega
  apply hS.image hinj
  apply (Set.finite_Iio v).subset
  rintro y ⟨n, ⟨hn2, hd⟩, rfl⟩
  have h1 := a_min n v hn2 hv (fun i hi _ => hcon i hi) (by rw [hd]; exact hqv)
  have h2 := hcon (n + 1) (by omega)
  show a (n + 1) < v
  omega

theorem req_of_prime_term (i : ℕ) (hp : (a i).Prime) : req i = 2 := by
  unfold req
  rw [Nat.Prime.primeFactors hp]
  simp

/-- Some prime is requested infinitely often. -/
theorem exists_inf : ∃ q : ℕ, ∀ N, ∃ n, N ≤ n ∧ req n = q := by
  by_contra hcon
  push Not at hcon
  choose B hB using hcon
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ t ∈ Finset.range (B 2), a t := ⟨_, rfl⟩
  have hprime_term : ∀ i, (a i).Prime → a i ≤ E := by
    intro i hi
    have hlt : i < B 2 := by
      by_contra hc
      exact hB 2 i (by omega) (req_of_prime_term i hi)
    rw [hE]
    exact le_sum (B 2) i hlt
  have hreq_le : ∀ n, 2 ≤ n → req n ≤ E := by
    intro n hn
    have hq := req_prime n
    by_cases hused : ∃ i, 0 < i ∧ i ≤ n ∧ a i = req n
    · obtain ⟨i, _, _, hai⟩ := hused
      have := hprime_term i (by rw [hai]; exact hq)
      omega
    · push Not at hused
      have h1 := a_min n (req n) hn hq.pos hused (dvd_refl _)
      have h2 := Nat.le_of_dvd (a_pos (n + 1) (by omega)) (a_dvd n hn)
      have h3 : a (n + 1) = req n := by omega
      have := hprime_term (n + 1) (by rw [h3]; exact hq)
      omega
  obtain ⟨N, hN⟩ : ∃ N, N = 2 + ∑ q ∈ Finset.range (E + 1), B q := ⟨_, rfl⟩
  have h1 := hreq_le N (by omega)
  have h2 : B (req N) ≤ ∑ q ∈ Finset.range (E + 1), B q :=
    Finset.single_le_sum (f := fun q => B q) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  exact hB (req N) N (by omega) rfl

/-- For a prime `q` and any `k` there are arbitrarily large multiples of `q` with exactly `k + 1`
distinct prime divisors. -/
theorem exists_omega (q : ℕ) (hq : q.Prime) (k M : ℕ) :
    ∃ x, M < x ∧ q ∣ x ∧ x.primeFactors.card = k + 1 := by
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  have hcard : ((Finset.range (k + 1)).image (Nat.nth Nat.Prime)).card = k + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hle : k ≤ (((Finset.range (k + 1)).image (Nat.nth Nat.Prime)).erase q).card := by
    have := Finset.pred_card_le_card_erase
      (s := (Finset.range (k + 1)).image (Nat.nth Nat.Prime)) (a := q)
    omega
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hle
  have hSprime : ∀ s ∈ S, s.Prime ∧ s ≠ q := by
    intro s hs
    have h1 := hS hs
    rw [Finset.mem_erase, Finset.mem_image] at h1
    obtain ⟨hne, j, _, rfl⟩ := h1
    exact ⟨Nat.prime_nth_prime j, hne⟩
  have hCpos : 0 < ∏ s ∈ S, s := Finset.prod_pos (fun s hs => (hSprime s hs).1.pos)
  refine ⟨q ^ (M + 1) * ∏ s ∈ S, s, ?_, ?_, ?_⟩
  · have h1 : M + 1 < q ^ (M + 1) := Nat.lt_pow_self hq.one_lt
    have h2 : q ^ (M + 1) * 1 ≤ q ^ (M + 1) * ∏ s ∈ S, s := Nat.mul_le_mul_left _ hCpos
    omega
  · exact Dvd.dvd.mul_right (dvd_pow_self q (by omega)) _
  · have hset : (q ^ (M + 1) * ∏ s ∈ S, s).primeFactors = insert q S := by
      ext p
      rw [Nat.mem_primeFactors, Finset.mem_insert]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
        · left
          exact (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)
        · right
          obtain ⟨s, hs, hps⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).1 h
          have := (Nat.prime_dvd_prime_iff_eq hp (hSprime s hs).1).1 hps
          rw [this]
          exact hs
      · rintro (rfl | hpS)
        · exact ⟨hq, Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _,
            (Nat.mul_pos (pow_pos hq.pos _) hCpos).ne'⟩
        · exact ⟨(hSprime p hpS).1, Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun s => s) hpS) _,
            (Nat.mul_pos (pow_pos hq.pos _) hCpos).ne'⟩
    rw [hset, Finset.card_insert_of_notMem, hSc]
    intro hqS
    exact (hSprime q hqS).2 rfl

theorem inf_all (k : ℕ) : ∀ N, ∃ n, N ≤ n ∧ req n = Nat.nth Nat.Prime k := by
  obtain ⟨q, hq⟩ := exists_inf
  have hqp : q.Prime := by
    obtain ⟨n, _, hn⟩ := hq 0
    rw [← hn]
    exact req_prime n
  intro N
  obtain ⟨x, hxM, hqx, hxc⟩ := exists_omega q hqp k (∑ t ∈ Finset.range N, a t)
  obtain ⟨n, hn0, hn⟩ := propagate q hq x (by omega) hqx
  refine ⟨n, ?_, ?_⟩
  · by_contra hc
    have := le_sum N n (by omega)
    omega
  · unfold req
    rw [hn, hxc]
    simp

theorem surj (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ a n = m := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m from hm) with h1 | h1
  · exact ⟨1, by norm_num, by rw [a_small 1 (by norm_num)]; exact h1⟩
  · have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hnth : Nat.nth Nat.Prime (Nat.count Nat.Prime (Nat.minFac m)) = Nat.minFac m :=
      Nat.nth_count hp
    apply propagate (Nat.minFac m) ?_ m hm (Nat.minFac_dvd m)
    rw [← hnth]
    exact inf_all _

end OmegaProof

theorem OMA.solution : type_of% @OMA.S_oeis_a363956.main :=
  ⟨OmegaProof.surj, OmegaProof.a_inj⟩
