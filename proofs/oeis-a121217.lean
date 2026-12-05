import OMAStatements.S_oeis_a121217

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a121217 Finset Nat

theorem s (n : ℕ) (h : n ≤ 3) : a n = n := by rw [a, dif_pos h]

theorem g {q x y : ℕ} (h : 2 ≤ q) (u : q ∣ x) (v : q ∣ y) (w : 2 ≤ y) : 1 < x.gcd y :=
  h.trans (le_of_dvd (gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd u v))

theorem l (N i : ℕ) (h : i < N) : a i ≤ (range N).sup a :=
  le_sup (mem_range.2 h)

theorem b (n : ℕ) : 2 ≤ n →
    2 ≤ a n ∧ (∀ i, 0 < i → i < n → a i ≠ a n) ∧ (4 ≤ n → 1 < (a n).gcd (a (n - 2))) :=
  Nat.strong_induction_on n fun n H r => by
  by_cases h : n < 4
  · rw [s n (by omega)]
    exact ⟨r, fun i _ _ => by rw [s i (by omega)]; omega, by omega⟩
  have := (H (n - 2) (by omega) (by omega)).1
  obtain ⟨_, u, w⟩ : a n ∈ (_ : Set ℕ) := by
    rw [a, dif_neg (by omega)]
    exact Nat.sInf_mem ⟨((range n).sup a + 1) * a (n - 2), by positivity,
      fun i _ h => by nlinarith [l n i i.2], g this (dvd_mul_left _ _) dvd_rfl this⟩
  exact ⟨by have := s 1 (by omega) ▸ u ⟨1, by omega⟩ one_pos; omega, fun i p h => u ⟨i, h⟩ p,
    fun _ => w⟩

theorem I (i j : ℕ) (p : 0 < i) (r : 0 < j) (h : a i = a j) : i = j :=
  le_antisymm (not_lt.1 fun c => (b i (by omega)).2.1 j r c h.symm)
    (not_lt.1 fun c => (b j (by omega)).2.1 i p c h)

theorem m (n x : ℕ) (h : 2 ≤ n) (p : 0 < x) (u : ∀ i, 0 < i → a i ≠ x)
    (r : 1 < x.gcd (a n)) : a (n + 2) ≤ x := by
  rw [a, dif_neg (by omega)]
  exact Nat.sInf_le ⟨p, fun i => u i, r⟩

theorem P (q v : ℕ) (o : 2 ≤ q) (H : ∀ N, ∃ n, N ≤ n ∧ q ∣ a n) (w : 0 < v) (u : q ∣ v) :
    ∃ n, 0 < n ∧ a n = v := by
  by_contra! c
  exact (Set.infinite_of_forall_exists_gt (s := {n | 2 ≤ n ∧ q ∣ a n}) fun B =>
    (H (B + 3)).imp fun n h => ⟨⟨by omega, h.2⟩, by omega⟩).image (f := (a <| · + 2))
    (fun i _ j _ h => Nat.add_right_cancel (I _ _ (by omega) (by omega) h))
    ((Set.finite_Iio v).subset fun _ ⟨n, ⟨h, d⟩, e⟩ =>
      e ▸ (m n v h w c (g o u d (b n h).1)).lt_of_ne (c _ (by omega)))

theorem S (k : ℕ) (o : 0 < k) : ∃ n, 0 < n ∧ a n = k := by
  by_cases h : k = 1
  · exact ⟨1, one_pos, h ▸ s 1 (by omega)⟩
  obtain ⟨q, r, H⟩ : ∃ q, 2 ≤ q ∧ ∀ N, ∃ n, N ≤ n ∧ q ∣ a n := by
    by_contra! c
    choose! B G using c
    obtain ⟨E, y⟩ : ∃ E, ∀ i, 2 ∣ a i → a i ≤ E :=
      ⟨_, fun i h => l (B 2) i (not_le.1 fun c => G 2 le_rfl i c h)⟩
    obtain ⟨K, z⟩ : ∃ K, ∀ q ≤ E, B q ≤ K := ⟨(range (E + 1)).sup B, fun q h => le_sup (mem_range_succ_iff.2 h)⟩
    have L : ∀ n, K + 2 ≤ n → a (n + 2) ∣ a n ∧ a (n + 2) < 2 * (a n).minFac := by
      intro n t
      have w := (b n (by omega)).1
      have p := minFac_prime (show a n ≠ 1 by omega)
      have j : E < (a n).minFac :=
        not_le.1 fun h => G _ p.two_le n (by have := z _ h; omega) (minFac_dvd _)
      have u : ∀ i, a i ≠ 2 * (a n).minFac := fun i h => by have := y i (h ▸ dvd_mul_right 2 _); omega
      have x := (m n _ (by omega) (by omega) (fun i _ => u i)
        (g p.two_le (dvd_mul_left _ _) (minFac_dvd _) w)).lt_of_ne (u _)
      have d : 1 < (a (n + 2)).gcd (a n) := (b (n + 2) (by omega)).2.2 (by omega)
      have := minFac_le_of_dvd d (Nat.gcd_dvd_right _ _)
      have := (b (n + 2) (by omega)).1
      exact ⟨eq_of_dvd_of_lt_two_mul (by omega) (Nat.gcd_dvd_left (a (n + 2)) (a n)) (by omega) ▸
        Nat.gcd_dvd_right _ _, x⟩
    obtain ⟨f, w⟩ := L (K + 2) le_rfl
    have x := (L (K + 2 + 2) (by omega)).1
    have := minFac_le_of_dvd (b (K + 2 + 2 + 2) (by omega)).1 (x.trans f)
    have := (b (K + 2 + 2) (by omega)).1
    have := I _ _ (by omega) (by omega) (eq_of_dvd_of_lt_two_mul (by omega) x (by omega))
    omega
  refine P _ k (minFac_prime h).two_le (fun N => ?_) o (minFac_dvd k)
  have v : 0 < ((range N).sup a + 1) * (q * k) := by positivity
  obtain ⟨n, -, t⟩ := P q _ r H v ((dvd_mul_right q k).mul_left _)
  refine ⟨n, ?_, t ▸ ((minFac_dvd k).mul_left q).mul_left _⟩
  have := le_of_dvd v (dvd_mul_right _ _)
  by_contra c
  have := l N n (by omega)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a121217.main :=
  ⟨S, I⟩
