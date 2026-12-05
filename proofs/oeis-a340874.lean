import OMAStatements.S_oeis_a340874

/-!
Proof for A340874. Part 1: the prime k-tuples hypothesis is applied to the nine pattern offsets
together with eight far offsets chosen by the Chinese remainder theorem; they force x to fixed
residues modulo 2, 3, 5, 7, 11 and 17, so that every number strictly between x and x + 42 that is
not x plus an offset has a small prime factor. Then the nine primes are consecutive and the matrix
of the nine consecutive primes starting at x is the pattern. Part 2: the determinant of the
pattern is 144 for every x.
-/

open OMA.S_oeis_a340874

namespace OMA.A340874Proof

def C : List ℕ := [0, 4, 10, 22, 24, 30, 34, 36, 42]

def L : List ℕ := [0, 4, 10, 22, 24, 30, 34, 36, 42, 171990, 144690, 150150, 480480, 360360, 300300, 180180, 120120]

theorem not_prime_of_dvd {n p : ℕ} (hp : 2 ≤ p) (hn : p < n) (hd : p ∣ n) : ¬ n.Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd p hd with h1 | h1 <;> omega

theorem adm : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ L, h % p ≠ r := by
  intro p hp
  by_cases hp17 : p ≤ 17
  · interval_cases p
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨1, by norm_num, by decide⟩
    · exact ⟨2, by norm_num, by decide⟩
    · exact absurd hp (by norm_num)
    · exact ⟨3, by norm_num, by decide⟩
    · exact absurd hp (by norm_num)
    · exact ⟨5, by norm_num, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨6, by norm_num, by decide⟩
    · exact absurd hp (by norm_num)
    · exact ⟨1, by norm_num, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨16, by norm_num, by decide⟩
  · have hcard : ((L.toFinset).image (· % p)).card < (Finset.range p).card := by
      rw [Finset.card_range]
      have h1 := Finset.card_image_le (s := L.toFinset) (f := (· % p))
      have h2 := List.toFinset_card_le (l := L)
      have h3 : L.length = 17 := rfl
      omega
    obtain ⟨r, hr, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨r, Finset.mem_range.1 hr, fun h hh he =>
      hnot (Finset.mem_image.2 ⟨h, List.mem_toFinset.2 hh, he⟩)⟩

theorem forced_mod (x p r : ℕ) (hp : 0 < p) (S : List ℕ)
    (hS : ∀ s < p, s ≠ r → ∃ h ∈ S, (s + h) % p = 0)
    (hnd : ∀ h ∈ S, ¬ p ∣ x + h) : x % p = r := by
  by_contra hne
  obtain ⟨h, hh, hs⟩ := hS (x % p) (Nat.mod_lt x hp) hne
  exact hnd h hh (Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_add_mod]; exact hs))

theorem dvd_of_mod (x p r j : ℕ) (hm : x % p = r) (hj : (r + j) % p = 0) : p ∣ x + j :=
  Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_add_mod, hm]; exact hj)

theorem small_lt (x j p : ℕ) (hx : 50 < x) (hp : p ≤ 50) : p < x + j := by omega

set_option maxHeartbeats 4000000 in
theorem window (x : ℕ) (hx : 50 < x) (hpr : ∀ h ∈ L, (x + h).Prime) :
    ∀ j, j < 43 → ((x + j).Prime ↔ j ∈ C) := by
  have P : ∀ h ∈ L, ∀ p, 2 ≤ p → p < x → ¬ p ∣ x + h := fun h hh p hp hpx hd =>
    not_prime_of_dvd hp (Nat.lt_of_lt_of_le hpx (Nat.le_add_right x h)) hd (hpr h hh)
  have m2 : x % 2 = 1 :=
    forced_mod x 2 1 (by norm_num) L (by decide) (fun h hh => P h hh 2 (by norm_num) (lt_of_le_of_lt (show 2 ≤ 50 by norm_num) hx))
  have m3 : x % 3 = 1 :=
    forced_mod x 3 1 (by norm_num) L (by decide) (fun h hh => P h hh 3 (by norm_num) (lt_of_le_of_lt (show 3 ≤ 50 by norm_num) hx))
  have m5 : x % 5 = 2 :=
    forced_mod x 5 2 (by norm_num) L (by decide) (fun h hh => P h hh 5 (by norm_num) (lt_of_le_of_lt (show 5 ≤ 50 by norm_num) hx))
  have m7 : x % 7 = 2 :=
    forced_mod x 7 2 (by norm_num) L (by decide) (fun h hh => P h hh 7 (by norm_num) (lt_of_le_of_lt (show 7 ≤ 50 by norm_num) hx))
  have m11 : x % 11 = 5 :=
    forced_mod x 11 5 (by norm_num) L (by decide) (fun h hh => P h hh 11 (by norm_num) (lt_of_le_of_lt (show 11 ≤ 50 by norm_num) hx))
  have m17 : x % 17 = 1 :=
    forced_mod x 17 1 (by norm_num) L (by decide) (fun h hh => P h hh 17 (by norm_num) (lt_of_le_of_lt (show 17 ≤ 50 by norm_num) hx))
  intro j hj
  interval_cases j
  · exact iff_of_true (hpr 0 (by decide)) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 1 2 hx (by norm_num))
      (dvd_of_mod x 2 1 1 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 3) (by norm_num) (small_lt x 2 3 hx (by norm_num))
      (dvd_of_mod x 3 1 2 m3 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 3 2 hx (by norm_num))
      (dvd_of_mod x 2 1 3 m2 (by norm_num))) (by decide)
  · exact iff_of_true (hpr 4 (by decide)) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 5 2 hx (by norm_num))
      (dvd_of_mod x 2 1 5 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 11) (by norm_num) (small_lt x 6 11 hx (by norm_num))
      (dvd_of_mod x 11 5 6 m11 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 7 2 hx (by norm_num))
      (dvd_of_mod x 2 1 7 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 3) (by norm_num) (small_lt x 8 3 hx (by norm_num))
      (dvd_of_mod x 3 1 8 m3 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 9 2 hx (by norm_num))
      (dvd_of_mod x 2 1 9 m2 (by norm_num))) (by decide)
  · exact iff_of_true (hpr 10 (by decide)) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 11 2 hx (by norm_num))
      (dvd_of_mod x 2 1 11 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 7) (by norm_num) (small_lt x 12 7 hx (by norm_num))
      (dvd_of_mod x 7 2 12 m7 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 13 2 hx (by norm_num))
      (dvd_of_mod x 2 1 13 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 3) (by norm_num) (small_lt x 14 3 hx (by norm_num))
      (dvd_of_mod x 3 1 14 m3 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 15 2 hx (by norm_num))
      (dvd_of_mod x 2 1 15 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 17) (by norm_num) (small_lt x 16 17 hx (by norm_num))
      (dvd_of_mod x 17 1 16 m17 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 17 2 hx (by norm_num))
      (dvd_of_mod x 2 1 17 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 5) (by norm_num) (small_lt x 18 5 hx (by norm_num))
      (dvd_of_mod x 5 2 18 m5 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 19 2 hx (by norm_num))
      (dvd_of_mod x 2 1 19 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 3) (by norm_num) (small_lt x 20 3 hx (by norm_num))
      (dvd_of_mod x 3 1 20 m3 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 21 2 hx (by norm_num))
      (dvd_of_mod x 2 1 21 m2 (by norm_num))) (by decide)
  · exact iff_of_true (hpr 22 (by decide)) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 23 2 hx (by norm_num))
      (dvd_of_mod x 2 1 23 m2 (by norm_num))) (by decide)
  · exact iff_of_true (hpr 24 (by decide)) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 25 2 hx (by norm_num))
      (dvd_of_mod x 2 1 25 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 3) (by norm_num) (small_lt x 26 3 hx (by norm_num))
      (dvd_of_mod x 3 1 26 m3 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 27 2 hx (by norm_num))
      (dvd_of_mod x 2 1 27 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 5) (by norm_num) (small_lt x 28 5 hx (by norm_num))
      (dvd_of_mod x 5 2 28 m5 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 29 2 hx (by norm_num))
      (dvd_of_mod x 2 1 29 m2 (by norm_num))) (by decide)
  · exact iff_of_true (hpr 30 (by decide)) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 31 2 hx (by norm_num))
      (dvd_of_mod x 2 1 31 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 3) (by norm_num) (small_lt x 32 3 hx (by norm_num))
      (dvd_of_mod x 3 1 32 m3 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 33 2 hx (by norm_num))
      (dvd_of_mod x 2 1 33 m2 (by norm_num))) (by decide)
  · exact iff_of_true (hpr 34 (by decide)) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 35 2 hx (by norm_num))
      (dvd_of_mod x 2 1 35 m2 (by norm_num))) (by decide)
  · exact iff_of_true (hpr 36 (by decide)) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 37 2 hx (by norm_num))
      (dvd_of_mod x 2 1 37 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 3) (by norm_num) (small_lt x 38 3 hx (by norm_num))
      (dvd_of_mod x 3 1 38 m3 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 39 2 hx (by norm_num))
      (dvd_of_mod x 2 1 39 m2 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 7) (by norm_num) (small_lt x 40 7 hx (by norm_num))
      (dvd_of_mod x 7 2 40 m7 (by norm_num))) (by decide)
  · exact iff_of_false (not_prime_of_dvd (p := 2) (by norm_num) (small_lt x 41 2 hx (by norm_num))
      (dvd_of_mod x 2 1 41 m2 (by norm_num))) (by decide)
  · exact iff_of_true (hpr 42 (by decide)) (by decide)

theorem count_congr' {p q : ℕ → Prop} {ip : DecidablePred p} {iq : DecidablePred q} :
    ∀ n : ℕ, (∀ k < n, (p k ↔ q k)) → Nat.count p n = Nat.count q n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [Nat.count_succ, Nat.count_succ, ih (fun k hk => h k (by omega))]
    by_cases hp : p n
    · have hq : q n := (h n (by omega)).1 hp
      simp [hp, hq]
    · have hq : ¬ q n := fun hq => hp ((h n (by omega)).2 hq)
      simp [hp, hq]

theorem count_window (x : ℕ) (hx : 50 < x) (hpr : ∀ h ∈ L, (x + h).Prime) (c : ℕ) (hc : c < 43) :
    Nat.count Nat.Prime (x + c) = Nat.count Nat.Prime x + Nat.count (fun k => k ∈ C) c := by
  rw [Nat.count_add]
  congr 1
  exact count_congr' c (fun k hk => window x hx hpr k (by omega))

theorem matrix_eq (x : ℕ) (hx : 50 < x) (hpr : ∀ h ∈ L, (x + h).Prime) :
    primeMatrix (Nat.count Nat.Prime x + 1) = pattern x := by
  have e : ∀ (i j c : ℕ), c < 43 → Nat.count (fun k => k ∈ C) c = 3 * i + j → c ∈ L →
      Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * i + j) = x + c := by
    intro i j c hc hct hcL
    have h1 : Nat.count Nat.Prime x + 1 - 1 + 3 * i + j = Nat.count Nat.Prime (x + c) := by
      rw [count_window x hx hpr c hc, hct]
      omega
    rw [h1]
    exact Nat.nth_count (hpr c hcL)
  ext i j
  fin_cases i <;> fin_cases j
  · show ((Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * 0 + 0) : ℕ) : ℤ) = (x : ℤ)
    exact_mod_cast e 0 0 0 (by norm_num) (by decide) (by decide)
  · show ((Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * 0 + 1) : ℕ) : ℤ) = (x : ℤ) + 4
    exact_mod_cast e 0 1 4 (by norm_num) (by decide) (by decide)
  · show ((Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * 0 + 2) : ℕ) : ℤ) = (x : ℤ) + 10
    exact_mod_cast e 0 2 10 (by norm_num) (by decide) (by decide)
  · show ((Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * 1 + 0) : ℕ) : ℤ) = (x : ℤ) + 22
    exact_mod_cast e 1 0 22 (by norm_num) (by decide) (by decide)
  · show ((Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * 1 + 1) : ℕ) : ℤ) = (x : ℤ) + 24
    exact_mod_cast e 1 1 24 (by norm_num) (by decide) (by decide)
  · show ((Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * 1 + 2) : ℕ) : ℤ) = (x : ℤ) + 30
    exact_mod_cast e 1 2 30 (by norm_num) (by decide) (by decide)
  · show ((Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * 2 + 0) : ℕ) : ℤ) = (x : ℤ) + 34
    exact_mod_cast e 2 0 34 (by norm_num) (by decide) (by decide)
  · show ((Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * 2 + 1) : ℕ) : ℤ) = (x : ℤ) + 36
    exact_mod_cast e 2 1 36 (by norm_num) (by decide) (by decide)
  · show ((Nat.nth Nat.Prime (Nat.count Nat.Prime x + 1 - 1 + 3 * 2 + 2) : ℕ) : ℤ) = (x : ℤ) + 42
    exact_mod_cast e 2 2 42 (by norm_num) (by decide) (by decide)

theorem det_pattern (x : ℕ) : (pattern x).det = (12 : ℤ) ^ 2 := by
  have h00 : pattern x 0 0 = (x : ℤ) := rfl
  have h01 : pattern x 0 1 = (x : ℤ) + 4 := rfl
  have h02 : pattern x 0 2 = (x : ℤ) + 10 := rfl
  have h10 : pattern x 1 0 = (x : ℤ) + 22 := rfl
  have h11 : pattern x 1 1 = (x : ℤ) + 24 := rfl
  have h12 : pattern x 1 2 = (x : ℤ) + 30 := rfl
  have h20 : pattern x 2 0 = (x : ℤ) + 34 := rfl
  have h21 : pattern x 2 1 = (x : ℤ) + 36 := rfl
  have h22 : pattern x 2 2 = (x : ℤ) + 42 := rfl
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

end OMA.A340874Proof

open OMA.A340874Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a340874.main := by
  refine ⟨?_, ?_⟩
  · intro hPT
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨x, hxB, hx⟩ := hPT L.toFinset (fun p hp => by
      obtain ⟨r, hr, h⟩ := adm p hp
      exact ⟨r, hr, fun h' hh' => h h' (List.mem_toFinset.1 hh')⟩) (Nat.nth Nat.Prime a + 50)
    have hpr : ∀ h ∈ L, (x + h).Prime := fun h hh => hx h (List.mem_toFinset.2 hh)
    refine ⟨Nat.count Nat.Prime x + 1, ⟨by omega, x, matrix_eq x (by omega) hpr⟩, ?_⟩
    have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime a) = a :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime a
    have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime a) ≤ Nat.count Nat.Prime x :=
      Nat.count_monotone (p := Nat.Prime) (show Nat.nth Nat.Prime a ≤ x by omega)
    omega
  · intro k x _ h
    rw [h]
    exact det_pattern x
