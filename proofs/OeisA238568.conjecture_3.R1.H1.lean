import OMAReductions.R_OeisA238568_conjecture_3_R1

namespace OMA.A568

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

theorem pl_complete : ∀ f x d, x < (d + 2 * f) * (d + 2 * f) →
    (∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0) → pl f x d = true := by
  intro f
  induction f with
  | zero => intro x d h _; simp only [pl, Nat.blt_eq]; simpa using h
  | succ f ih =>
    intro x d h hm
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hx : x < d * d
    · exact Or.inl hx
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hm d le_rfl (by omega)), ih x (d + 2) (by nlinarith) ?_⟩
      intro m hm' hmx
      exact hm m (by omega) hmx

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_iff (x : ℕ) : pr x = true ↔ x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact Nat.prime_two
    · by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hd := Nat.minFac_dvd x
      have hodd : x.minFac % 2 = 1 := by
        rcases h4.eq_two_or_odd with h5 | h5
        · rw [h5] at hd; omega
        · exact h5
      rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
      · omega
      · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, pl_complete _ _ _ (by nlinarith) ?_⟩
      intro m hm hmx h0
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1; nlinarith [hp.two_le]

def run : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _, T => T.isEmpty
  | f + 1, m, c, T => match T with
    | [] => true
    | e :: T' => if e.2.1 * e.1 + 1 = m then Nat.beq e.2.2 c && run f (m + 1) (c + if pr m then 1 else 0) T'
      else run f (m + 1) (c + if pr m then 1 else 0) T

theorem run_sound : ∀ f m c T, run f m c T = true → c = Nat.count Nat.Prime m →
    T.Pairwise (fun a b => a.2.1 * a.1 < b.2.1 * b.1) → (∀ e ∈ T, m ≤ e.2.1 * e.1 + 1) →
    ∀ e ∈ T, Nat.count Nat.Prime (e.2.1 * e.1 + 1) = e.2.2 := by
  intro f
  induction f with
  | zero =>
    intro m c T h _ _ _ e he
    simp only [run, List.isEmpty_iff] at h
    simp [h] at he
  | succ f ih =>
    intro m c T h hc hs hm e he
    have hstep : c + (if pr m then 1 else 0) = Nat.count Nat.Prime (m + 1) := by
      rw [Nat.count_succ, hc]
      by_cases hp : m.Prime
      · simp [hp, (pr_iff m).2 hp]
      · simp [hp, Bool.eq_false_iff.2 (fun h => hp ((pr_iff m).1 h))]
    rcases T with _ | ⟨a, T'⟩
    · simp at he
    · simp only [run] at h
      rw [List.pairwise_cons] at hs
      by_cases ha : a.2.1 * a.1 + 1 = m
      · rw [if_pos ha] at h
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        rcases List.mem_cons.1 he with rfl | he'
        · rw [ha, ← hc, h.1]
        · exact ih _ _ _ h.2 hstep hs.2 (fun x hx => by have := hs.1 x hx; omega) e he'
      · rw [if_neg ha] at h
        exact ih _ _ _ h hstep (List.pairwise_cons.2 hs) (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx'
          · have := hm x (List.mem_cons_self ..); omega
          · have := hs.1 x hx'; have := hm a (List.mem_cons_self ..); omega) e he

def D : List (ℕ × ℕ × ℕ) := [(8, 1, 4), (10, 1, 4), (22, 1, 8), (9, 3, 9), (31, 1, 11), (11, 3, 11), (7, 5, 11), (41, 1, 13), (44, 1, 14), (46, 1, 14), (14, 4, 16), (15, 4, 17), (66, 1, 18), (67, 1, 19), (17, 4, 19), (23, 3, 19), (12, 6, 20), (16, 5, 22), (83, 1, 23), (21, 4, 23), (85, 1, 23), (43, 2, 23), (29, 3, 23), (18, 5, 24), (24, 4, 24), (97, 1, 25), (34, 3, 26), (30, 4, 30), (13, 10, 31), (69, 2, 33), (20, 7, 34), (25, 6, 35), (79, 2, 37), (82, 2, 38), (28, 7, 44), (52, 4, 46), (71, 3, 47), (19, 12, 49), (58, 4, 50), (39, 6, 51), (80, 3, 52), (35, 7, 53), (84, 3, 54), (37, 7, 55), (38, 7, 56), (45, 6, 57), (92, 3, 58), (93, 3, 59), (100, 3, 62), (26, 12, 64), (36, 9, 66), (68, 5, 68), (70, 5, 70), (32, 11, 70), (51, 7, 71), (60, 6, 72), (49, 8, 77), (86, 5, 82), (27, 16, 83), (55, 8, 85), (56, 8, 86), (75, 6, 87), (59, 8, 91), (72, 7, 96), (33, 16, 99), (61, 9, 101), (47, 12, 103), (54, 11, 108), (48, 13, 114), (42, 15, 114), (50, 13, 118), (63, 11, 125), (81, 9, 129), (53, 14, 131), (40, 19, 134), (89, 9, 139), (62, 15, 158), (96, 10, 162), (95, 11, 175), (65, 17, 185), (87, 13, 189), (90, 13, 192), (74, 16, 194), (73, 17, 203), (94, 14, 214), (78, 17, 216), (57, 24, 219), (64, 24, 242), (88, 18, 250), (91, 18, 259), (76, 23, 272), (77, 24, 283), (98, 19, 284), (99, 20, 299)]

theorem hD : run 1982 0 0 D = true ∧ D.Pairwise (fun a b => a.2.1 * a.1 < b.2.1 * b.1) ∧
    (∀ e ∈ D, 0 < e.2.1 ∧ e.2.1 < e.1 ∧ pr (e.1 ^ 2 + e.2.2 - 1) = true) ∧
    ∀ n < 101, 6 < n → ∃ e ∈ D, e.1 = n := by
  set_option maxRecDepth 100000 in decide +kernel

end OMA.A568

theorem OMA.solution : OMA.R_OeisA238568_conjecture_3_R1.H1 := by
  intro n h1 h2
  obtain ⟨hr, hs, hp, hn⟩ := OMA.A568.hD
  obtain ⟨e, he, rfl⟩ := hn n (by omega) h1
  obtain ⟨k0, k1, k2⟩ := hp e he
  refine ⟨e.2.1, k0, k1, ?_⟩
  have := OMA.A568.run_sound _ _ _ _ hr rfl hs (fun _ _ => Nat.zero_le _) e he
  rw [show Nat.primeCounting (e.2.1 * e.1) = e.2.2 from this]
  exact (OMA.A568.pr_iff _).1 k2
