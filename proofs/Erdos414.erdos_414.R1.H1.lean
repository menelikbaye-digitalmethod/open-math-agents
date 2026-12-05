import OMAReductions.R_Erdos414_erdos_414_R1

/-!
# Proof of `Erdos414.erdos_414.R1.H1`

Verifies that every starting value `1 ≤ n ≤ 200` merges with the orbit of `1`
under `h(n) = n + τ(n)`. All intermediate values stay below `247 < 16 ^ 2`, so
`τ(n)` is computed in O(√n) time up to `16` and merged by strong induction on
an explicit step-distance table to the first 39 elements of the orbit of `1`.
-/

section

open Erdos414

private def tauFast (n : ℕ) : ℕ :=
  2 * ((List.range 16).filter (fun d => decide (0 < d) && decide (n % d = 0) && decide (d * d < n))).length +
  ((List.range 16).filter (fun d => decide (0 < d) && decide (n % d = 0) && decide (d * d = n))).length

private lemma tauFast_eq (n : ℕ) (hn0 : 0 < n) (hn : n < 256) :
    tauFast n = n.divisors.card := by
  have hn_ne : n ≠ 0 := hn0.ne'
  let S1 := n.divisors.filter (fun d => d * d < n)
  let S2 := n.divisors.filter (fun d => d * d = n)
  let S3 := n.divisors.filter (fun d => n < d * d)
  have hpart : n.divisors = S1 ∪ (S2 ∪ S3) := by
    ext d
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_trichotomy (d * d) n with h | h | h
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr (Or.inl ⟨hd, h⟩)
      · exact Or.inr (Or.inr ⟨hd, h⟩)
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hd12 : Disjoint S1 (S2 ∪ S3) := by
    rw [Finset.disjoint_left]
    intro d h1 h23
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h1 h23
    rcases h23 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro d h2 h3
    simp only [S2, S3, Finset.mem_filter] at h2 h3
    omega
  have hcard_split : n.divisors.card = S1.card + S2.card + S3.card := by
    rw [hpart, Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd23, add_assoc]
  have hS3 : S3.card = S1.card := by
    symm
    refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd
      simp only [S1, S3, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, _⟩, hlt⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hd_lt_q : d < n / d := by nlinarith
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hn_ne⟩, ?_⟩
      nlinarith
    · intro d1 hd1 d2 hd2 heq
      simp only [S1, Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have h1 : d1 * (n / d1) = n := Nat.mul_div_cancel' hd1.1.1
      have h2 : d2 * (n / d2) = n := Nat.mul_div_cancel' hd2.1.1
      have hq_pos : 0 < n / d2 := Nat.div_pos (Nat.le_of_dvd hn0 hd2.1.1) (Nat.pos_of_dvd_of_pos hd2.1.1 hn0)
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
    · intro e he
      simp only [S1, S3, Finset.mem_filter, Nat.mem_divisors] at he ⊢
      rcases he with ⟨⟨hdvd, _⟩, hgt⟩
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hdvd hn0
      have hmul : e * (n / e) = n := Nat.mul_div_cancel' hdvd
      have hq_lt_e : n / e < e := by nlinarith
      have hq_pos : 0 < n / e := Nat.div_pos (Nat.le_of_dvd hn0 hdvd) he_pos
      refine ⟨n / e, ⟨⟨Nat.div_dvd_of_dvd hdvd, hn_ne⟩, ?_⟩, ?_⟩
      · nlinarith
      · exact Nat.div_eq_of_eq_mul_right hq_pos (by linarith)
  have hL1 : ((List.range 16).filter
      (fun d => decide (0 < d) && decide (n % d = 0) && decide (d * d < n))).length = S1.card := by
    have hnd : ((List.range 16).filter
        (fun d => decide (0 < d) && decide (n % d = 0) && decide (d * d < n))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext d
    simp only [S1, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, ⟨⟨_, hmod⟩, hlt⟩⟩
      exact ⟨⟨Nat.dvd_of_mod_eq_zero hmod, hn_ne⟩, hlt⟩
    · rintro ⟨⟨hdvd, _⟩, hlt⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
      have hd16 : d < 16 := by nlinarith
      exact ⟨hd16, ⟨hd_pos, Nat.mod_eq_zero_of_dvd hdvd⟩, hlt⟩
  have hL2 : ((List.range 16).filter
      (fun d => decide (0 < d) && decide (n % d = 0) && decide (d * d = n))).length = S2.card := by
    have hnd : ((List.range 16).filter
        (fun d => decide (0 < d) && decide (n % d = 0) && decide (d * d = n))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext d
    simp only [S2, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, ⟨⟨_, hmod⟩, heq⟩⟩
      exact ⟨⟨Nat.dvd_of_mod_eq_zero hmod, hn_ne⟩, heq⟩
    · rintro ⟨⟨hdvd, _⟩, heq⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
      have hd16 : d < 16 := by nlinarith
      exact ⟨hd16, ⟨hd_pos, Nat.mod_eq_zero_of_dvd hdvd⟩, heq⟩
  unfold tauFast
  rw [hL1, hL2, hcard_split, hS3]
  omega

private def hFast (n : ℕ) : ℕ := n + tauFast n

private lemma hFast_eq_h (n : ℕ) (hn0 : 0 < n) (hn : n < 256) :
    hFast n = h n := by
  unfold hFast h
  rw [tauFast_eq n hn0 hn]

private def orb1 : List ℕ :=
  [1, 2, 4, 7, 9, 12, 18, 24, 32, 38, 42, 50, 56, 64, 71, 73, 75, 81, 86, 90,
   102, 110, 118, 122, 126, 138, 146, 150, 162, 172, 178, 182, 190, 198, 210,
   226, 230, 238, 246]

private def dist : List ℕ :=
  [99, 0, 0, 2, 0, 1, 3, 0, 1, 0, 2, 8, 0, 7, 1, 6, 5, 6, 0, 5, 3, 4, 3, 4, 0,
   3, 2, 13, 2, 13, 1, 12, 0, 11, 1, 10, 8, 10, 0, 9, 7, 9, 0, 8, 1, 7, 1, 8, 6,
   7, 0, 6, 6, 6, 5, 5, 0, 4, 5, 4, 26, 3, 4, 2, 0, 2, 3, 2, 3, 1, 2, 0, 25, 0,
   2, 0, 2, 1, 1, 1, 1, 0, 1, 39, 24, 38, 0, 37, 24, 37, 0, 36, 4, 36, 4, 35,
   23, 35, 3, 34, 34, 35, 0, 34, 2, 33, 1, 34, 22, 33, 0, 32, 1, 32, 1, 31, 1,
   30, 0, 30, 21, 3, 0, 29, 2, 28, 0, 28, 21, 27, 1, 27, 20, 26, 1, 22, 20, 25,
   0, 24, 3, 23, 1, 21, 19, 22, 0, 20, 2, 21, 0, 20, 2, 19, 1, 19, 5, 19, 1, 18,
   1, 17, 0, 17, 2, 16, 2, 2, 4, 1, 1, 15, 0, 15, 1, 14, 3, 14, 0, 14, 1, 13, 0,
   12, 3, 12, 2, 11, 2, 11, 0, 10, 2, 9, 1, 8, 8, 10, 0, 9, 4, 8, 99, 7, 99, 7,
   1, 6, 99, 6, 0, 99, 3, 5, 99, 99, 99, 4, 2, 99, 99, 3, 1, 99, 99, 2, 99, 99,
   99, 99, 0, 99, 99, 99, 1, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0]

private lemma orb1_zero : orb1[0]! = 1 := by decide

set_option maxRecDepth 4096 in
private lemma orb1_step :
    ∀ j : Fin 38, 0 < orb1[j.val]! ∧ orb1[j.val]! < 256 ∧
      hFast (orb1[j.val]!) = orb1[j.val + 1]! := by decide +kernel

set_option maxRecDepth 4096 in
private lemma dist_le200 :
    ∀ n : Fin 200, dist[n.val + 1]! < 50 := by decide +kernel

set_option maxRecDepth 4096 in
private lemma dist_step :
    ∀ n : Fin 246, dist[n.val + 1]! < 50 →
      (dist[n.val + 1]! = 0 ∧ ∃ j : Fin 39, orb1[j.val]! = n.val + 1) ∨
      (0 < hFast (n.val + 1) ∧ hFast (n.val + 1) ≤ 246 ∧
        dist[hFast (n.val + 1)]! < dist[n.val + 1]!) := by decide +kernel

private lemma orb1_eq_iterate (j : ℕ) (hj : j < 39) : h^[j] 1 = orb1[j]! := by
  induction j with
  | zero => exact orb1_zero.symm
  | succ k ih =>
    have hk : k < 38 := by omega
    have hst := orb1_step ⟨k, hk⟩
    rw [Function.iterate_succ_apply', ih (by omega), ← hFast_eq_h _ hst.1 hst.2.1]
    exact hst.2.2

private lemma merges_of_dist_lt :
    ∀ d : ℕ, ∀ n : ℕ, 0 < n → n ≤ 246 → dist[n]! = d → d < 50 →
      ∃ i j : ℕ, h^[i] n = h^[j] 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro n hn0 hn246 hd hd50
    have hst := dist_step ⟨n - 1, by omega⟩
    have hidx : n - 1 + 1 = n := by omega
    simp only [hidx] at hst
    rcases hst (hd ▸ hd50) with ⟨_, j, hj⟩ | ⟨hpos, hle, hlt⟩
    · refine ⟨0, j.val, ?_⟩
      rw [Function.iterate_zero_apply, orb1_eq_iterate j.val j.isLt, hj]
    · have hh : hFast n = h n := hFast_eq_h n hn0 (by omega)
      rw [hh] at hpos hle hlt
      obtain ⟨i, j, hij⟩ := ih (dist[h n]!) (hd ▸ hlt) (h n) hpos hle rfl (by omega)
      refine ⟨i + 1, j, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hij

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1.H1 := by
  intro n hn0 hn200
  have hd50 : dist[n]! < 50 := by
    have h := dist_le200 ⟨n - 1, by omega⟩
    have hidx : n - 1 + 1 = n := by omega
    simpa [hidx] using h
  exact merges_of_dist_lt dist[n]! n hn0 (by omega) rfl hd50

end
