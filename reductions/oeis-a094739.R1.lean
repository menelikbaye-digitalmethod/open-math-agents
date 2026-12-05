import OMAStatements.S_oeis_a094739

/-!
# Reduction oeis-a094739.R1 of A094739 (numbers with a unique partition into three squares)

Lehmer's claim: the positive `m` with `4 ∤ m` and exactly one partition
`m = a^2 + b^2 + c^2`, `0 ≤ a ≤ b ≤ c`, are the 33 listed numbers `1, 2, ..., 403, 427`.

This file proves, unconditionally:

* the 33 listed numbers have exactly one partition (kernel computation, `listed`);
* `m ≡ 7 (mod 8)`: no partition (squares mod 8);
* every `m < 428` with `4 ∤ m`, `m ≢ 7 (mod 8)`, not listed, has two partitions (explicit
  witnesses, `small`);
* every `m` that is not squarefree has two partitions, given Legendre's three-square theorem
  (`H1`) and the lifting lemma `H2`: if `p^2 ∣ m` with `p` an odd prime and `k = m / p^2`, then
  `k` is a sum of three squares (`H1`, since `k ≡ m (mod 8)` and `4 ∤ k`), which gives the
  partition `(p x, p y, p z)` of `m` with all parts divisible by `p`, while `H2` gives a partition
  of `m = p^2 k` whose parts are not all divisible by `p` (`nonsquarefree`).

`H1` is Legendre's three-square theorem, stated exactly as the step
`Erdos1107.erdos_1107.variants.two.R2.H1` that is already proved on main. `H2` is proved by a
quaternion rotation: for `p = s^2 + t^2 + u^2 + w^2` (Lagrange) the Euler-Rodrigues matrix of the
quaternion `s + t i + u j + w k` maps a solution of `x^2 + y^2 + z^2 = k` to one of
`p^2 k`, and among six such quaternions (permuting `t, u, w`, and multiplying by `i`) one gives a
solution not divisible by `p`.

What is left is `H3`: a squarefree `m > 427`, `m ≢ 7 (mod 8)`, has two partitions. It holds all
the class-number depth of the problem and is a consequence of published theorems that are not
formalized here. One partition accounts for at most 48 signed ordered representations, and
Gauss's formula gives `r_3(m) = 24 h(-m)` for squarefree `m ≡ 3 (mod 8)`, `m > 3`, and
`r_3(m) = 12 h(-4m)` for squarefree `m ≡ 1, 2 (mod 4)`, `m > 1` (fundamental discriminants). So a
unique partition forces, for `m ≡ 3 (mod 8)`, `24 h(-m) ≤ 48`, that is `h(-m) ≤ 2`, hence
`m ≤ 427` (class numbers one and two: Heegner, Baker, Stark); and for `m ≡ 1, 2 (mod 4)`,
`12 h(-4m) ≤ 48`, that is `h(-4m) ≤ 4`, hence `4 m ≤ 1555` (class numbers up to four: Arno 1992;
Watkins 2004 for all `h ≤ 100`). This is why the OEIS entry cites Arno for completeness.
-/

namespace OMA.R_oeis_a094739_R1

open OMA.S_oeis_a094739

/-- Legendre's three-square theorem: every `n` not of the form `4^a (8 b + 7)` is a sum of three
squares. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n

/-- Lifting through an odd prime square: if `k > 0` is a sum of three squares and `p` is an odd
prime, then `p^2 k` is a sum of three squares that are not all divisible by `p`. -/
def H2 : Prop :=
  ∀ p k x y z : ℕ, p.Prime → p ≠ 2 → 0 < k → x ^ 2 + y ^ 2 + z ^ 2 = k →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = p ^ 2 * k ∧ ¬ (p ∣ u ∧ p ∣ v ∧ p ∣ w)

/-- The residual: a squarefree `m > 427` with `m ≢ 7 (mod 8)` has two different partitions into
three squares. -/
def H3 : Prop :=
  ∀ m : ℕ, Squarefree m → 427 < m → m % 8 ≠ 7 →
    ∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 = m ∧ (a, b, c) ≠ (a', b', c')

/-! ## Partitions -/

theorem reps_eq {n k : ℕ} (hk : n < k ^ 2) : reps n =
    ((Finset.range k ×ˢ Finset.range k ×ˢ Finset.range k).filter fun t =>
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n).card := by
  unfold reps
  congr 1
  ext ⟨a, b, c⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    have hb : ∀ z, z ^ 2 ≤ n → z < k := by
      intro z hz
      by_contra hc
      have := Nat.pow_le_pow_left (not_lt.1 hc) 2
      omega
    exact ⟨⟨hb a (by omega), hb b (by omega), hb c (by omega)⟩, h1, h2, h3⟩
  · rintro ⟨-, h1, h2, h3⟩
    have hb : ∀ z, z ^ 2 ≤ n → z < n + 1 := by
      intro z hz
      have := Nat.le_self_pow two_ne_zero z
      omega
    exact ⟨⟨hb a (by omega), hb b (by omega), hb c (by omega)⟩, h1, h2, h3⟩

/-- Two different partitions: `reps n ≠ 1`. -/
theorem reps_ne_one_of_two {n a b c a' b' c' : ℕ} (h : a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = n)
    (h' : a' ≤ b' ∧ b' ≤ c' ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 = n) (hne : (a, b, c) ≠ (a', b', c')) :
    reps n ≠ 1 := by
  intro h1
  unfold reps at h1
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
  have mem : ∀ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = n →
      (x, y, z) ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n) := by
    intro x y z hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hb : ∀ w, w ^ 2 ≤ n → w < n + 1 := by
      intro w hw
      have := Nat.le_self_pow two_ne_zero w
      omega
    exact ⟨⟨hb x (by omega), hb y (by omega), hb z (by omega)⟩, hx⟩
  have hs := mem a b c h
  have ht := mem a' b' c' h'
  rw [hu, Finset.mem_singleton] at hs ht
  exact hne (hs.trans ht.symm)

/-- Every way of writing `n` as a sum of three squares, sorted, is a partition. -/
theorem sort3 {n x y z : ℕ} (h : x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ∃ a b c : ℕ, (a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = n) ∧
      ((a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨ (a = y ∧ b = x ∧ c = z) ∨
        (a = y ∧ b = z ∧ c = x) ∨ (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x)) := by
  rcases le_total x y with hxy | hxy <;> rcases le_total y z with hyz | hyz <;>
    rcases le_total x z with hxz | hxz
  all_goals first
    | exact ⟨x, y, z, ⟨by omega, by omega, by rw [← h]⟩, by simp⟩
    | exact ⟨x, z, y, ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩
    | exact ⟨y, x, z, ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩
    | exact ⟨y, z, x, ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩
    | exact ⟨z, x, y, ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩
    | exact ⟨z, y, x, ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩

theorem sq_mod_eight (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h := Nat.mod_lt a (show 8 > 0 by norm_num)
  have e : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := Nat.pow_mod a 2 8
  rw [e]
  interval_cases (a % 8) <;> simp

/-- No sum of three squares is `7 (mod 8)`. -/
theorem reps_ne_one_seven {n : ℕ} (h7 : n % 8 = 7) : reps n ≠ 1 := by
  intro h1
  unfold reps at h1
  obtain ⟨⟨a, b, c⟩, hu⟩ := Finset.card_eq_one.1 h1
  have hm : (a, b, c) ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n) := by
    rw [hu]; exact Finset.mem_singleton_self _
  simp only [Finset.mem_filter] at hm
  obtain ⟨-, -, -, hs⟩ := hm
  have := sq_mod_eight a
  have := sq_mod_eight b
  have := sq_mod_eight c
  omega

/-! ## The finite part -/

/-- The 33 listed numbers are positive, not divisible by 4, and have exactly one partition. -/
theorem listed {m : ℕ} (hm : m ∈ known) : 0 < m ∧ ¬ 4 ∣ m ∧ reps m = 1 := by
  have hpos : ∀ q ∈ known, 0 < q ∧ ¬ 4 ∣ q := by decide +kernel
  refine ⟨(hpos m hm).1, (hpos m hm).2, ?_⟩
  simp only [known, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [reps_eq (k := 2) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 2) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 2) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 3) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 3) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 4) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 4) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 4) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 4) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 5) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 5) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 5) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 6) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 6) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 7) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 7) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 7) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 7) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 8) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 9) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 9) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 9) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 10) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 10) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 11) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 12) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 12) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 13) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 14) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 16) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 16) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 21) (by norm_num)]; decide +kernel
  · rw [reps_eq (k := 21) (by norm_num)]; decide +kernel

set_option synthInstance.maxSize 4096 in
/-- Below 428, every number that is not listed, not divisible by 4 and not `7 (mod 8)` has two
partitions (explicit witnesses). -/
theorem small {m : ℕ} (hm : m < 428) (h4 : m % 4 ≠ 0) (h7 : m % 8 ≠ 7) (hk : m ∉ known) :
    reps m ≠ 1 := by
  have key : ∀ q < 428, q % 4 ≠ 0 → q % 8 ≠ 7 → q ∉ known →
      ∃ e ∈ ([(9, (1, 2, 2), (0, 0, 3)), (17, (2, 2, 3), (0, 1, 4)), (18, (0, 3, 3), (1, 1, 4)), (25, (0, 3, 4), (0, 0, 5)), (26, (1, 3, 4), (0, 1, 5)), (27, (3, 3, 3), (1, 1, 5)), (29, (2, 3, 4), (0, 2, 5)), (33, (1, 4, 4), (2, 2, 5)), (34, (3, 3, 4), (0, 3, 5)), (38, (2, 3, 5), (1, 1, 6)), (41, (3, 4, 4), (0, 4, 5)), (45, (2, 4, 5), (0, 3, 6)), (49, (2, 3, 6), (0, 0, 7)), (50, (3, 4, 5), (0, 5, 5)), (51, (1, 5, 5), (1, 1, 7)), (53, (1, 4, 6), (0, 2, 7)), (54, (2, 5, 5), (3, 3, 6)), (57, (4, 4, 5), (2, 2, 7)), (59, (3, 5, 5), (1, 3, 7)), (61, (3, 4, 6), (0, 5, 6)), (62, (1, 5, 6), (2, 3, 7)), (65, (2, 5, 6), (0, 4, 7)), (66, (4, 5, 5), (1, 4, 7)), (69, (2, 4, 7), (1, 2, 8)), (73, (1, 6, 6), (0, 3, 8)), (74, (3, 4, 7), (0, 5, 7)), (75, (5, 5, 5), (1, 5, 7)), (77, (4, 5, 6), (2, 3, 8)), (81, (3, 6, 6), (4, 4, 7)), (82, (3, 3, 8), (0, 1, 9)), (83, (3, 5, 7), (1, 1, 9)), (85, (0, 6, 7), (0, 2, 9)), (86, (5, 5, 6), (1, 6, 7)), (89, (2, 6, 7), (3, 4, 8)), (90, (4, 5, 7), (1, 5, 8)), (94, (3, 6, 7), (2, 3, 9)), (97, (5, 6, 6), (0, 4, 9)), (98, (0, 7, 7), (3, 5, 8)), (99, (5, 5, 7), (1, 7, 7)), (101, (4, 6, 7), (1, 6, 8))] ++
        [(102, (2, 7, 7), (1, 1, 10)), (105, (4, 5, 8), (1, 2, 10)), (106, (3, 4, 9), (0, 5, 9)), (107, (3, 7, 7), (1, 5, 9)), (109, (3, 6, 8), (0, 3, 10)), (110, (5, 6, 7), (2, 5, 9)), (113, (0, 7, 8), (4, 4, 9)), (114, (4, 7, 7), (5, 5, 8)), (117, (2, 7, 8), (0, 6, 9)), (118, (1, 6, 9), (3, 3, 10)), (121, (6, 6, 7), (2, 6, 9)), (122, (3, 7, 8), (4, 5, 9)), (123, (5, 7, 7), (1, 1, 11)), (125, (5, 6, 8), (3, 4, 10)), (126, (3, 6, 9), (1, 5, 10)), (129, (4, 7, 8), (1, 8, 8)), (130, (0, 7, 9), (0, 3, 11)), (131, (5, 5, 9), (1, 7, 9)), (134, (6, 7, 7), (2, 7, 9)), (137, (3, 8, 8), (1, 6, 10)), (138, (5, 7, 8), (1, 4, 11)), (139, (3, 7, 9), (3, 3, 11)), (141, (4, 5, 10), (2, 4, 11)), (145, (0, 8, 9), (3, 6, 10)), (146, (4, 7, 9), (1, 8, 9)), (147, (7, 7, 7), (1, 5, 11)), (149, (6, 7, 8), (2, 8, 9)), (150, (5, 5, 10), (1, 7, 10)), (153, (5, 8, 8), (6, 6, 9)), (154, (3, 8, 9), (1, 3, 12)), (155, (5, 7, 9), (3, 5, 11)), (157, (0, 6, 11), (2, 3, 12)), (158, (3, 7, 10), (1, 6, 11)), (161, (4, 8, 9), (5, 6, 10)), (162, (7, 7, 8), (0, 9, 9)), (165, (4, 7, 10), (1, 8, 10)), (166, (6, 7, 9), (2, 9, 9)), (169, (3, 4, 12), (0, 5, 12)), (170, (5, 8, 9), (0, 7, 11)), (171, (3, 9, 9), (5, 5, 11))] ++
        [(173, (3, 8, 10), (4, 6, 11)), (174, (5, 7, 10), (2, 7, 11)), (177, (7, 8, 8), (2, 2, 13)), (178, (4, 9, 9), (3, 5, 12)), (179, (7, 7, 9), (3, 7, 11)), (181, (6, 8, 9), (0, 9, 10)), (182, (1, 9, 10), (5, 6, 11)), (185, (6, 7, 10), (2, 9, 10)), (186, (4, 7, 11), (1, 8, 11)), (187, (5, 9, 9), (3, 3, 13)), (189, (5, 8, 10), (2, 8, 11)), (193, (6, 6, 11), (0, 7, 12)), (194, (7, 8, 9), (3, 8, 11)), (195, (5, 7, 11), (1, 5, 13)), (197, (4, 9, 10), (2, 7, 12)), (198, (6, 9, 9), (7, 7, 10)), (201, (1, 10, 10), (4, 8, 11)), (202, (0, 9, 11), (3, 7, 12)), (203, (1, 9, 11), (3, 5, 13)), (205, (5, 6, 12), (0, 6, 13)), (206, (5, 9, 10), (6, 7, 11)), (209, (8, 8, 9), (3, 10, 10)), (210, (5, 8, 11), (4, 5, 13)), (211, (7, 9, 9), (3, 9, 11)), (213, (7, 8, 10), (1, 4, 14)), (214, (3, 6, 13), (3, 3, 14)), (217, (6, 9, 10), (3, 8, 12)), (218, (4, 9, 11), (5, 7, 12)), (219, (7, 7, 11), (5, 5, 13)), (221, (6, 8, 11), (0, 10, 11)), (222, (1, 10, 11), (2, 7, 13)), (225, (5, 10, 10), (2, 10, 11)), (226, (8, 9, 9), (1, 9, 12)), (227, (5, 9, 11), (3, 7, 13)), (229, (6, 7, 12), (2, 9, 12)), (230, (7, 9, 10), (3, 10, 11)), (233, (5, 8, 12), (0, 8, 13)), (234, (7, 8, 11), (3, 9, 12)), (237, (4, 10, 11), (2, 8, 13)), (238, (6, 9, 11), (2, 3, 15))] ++
        [(241, (4, 9, 12), (6, 6, 13)), (242, (0, 11, 11), (7, 7, 12)), (243, (9, 9, 9), (1, 11, 11)), (245, (8, 9, 10), (1, 10, 12)), (246, (5, 10, 11), (2, 11, 11)), (249, (7, 10, 10), (8, 8, 11)), (250, (5, 9, 12), (0, 9, 13)), (251, (7, 9, 11), (3, 11, 11)), (254, (6, 7, 13), (2, 9, 13)), (257, (6, 10, 11), (7, 8, 12)), (258, (4, 11, 11), (5, 8, 13)), (259, (3, 9, 13), (3, 5, 15)), (261, (6, 9, 12), (4, 7, 14)), (262, (9, 9, 10), (1, 6, 15)), (265, (0, 11, 12), (2, 6, 15)), (266, (8, 9, 11), (1, 11, 12)), (267, (5, 11, 11), (7, 7, 13)), (269, (5, 10, 12), (2, 11, 12)), (270, (7, 10, 11), (1, 10, 13)), (273, (2, 10, 13), (1, 4, 16)), (274, (7, 9, 12), (3, 11, 12)), (275, (5, 9, 13), (5, 5, 15)), (277, (0, 9, 14), (4, 6, 15)), (278, (6, 11, 11), (3, 10, 13)), (281, (9, 10, 10), (4, 11, 12)), (282, (7, 8, 13), (1, 5, 16)), (283, (9, 9, 11), (3, 7, 15)), (285, (8, 10, 11), (4, 10, 13)), (286, (6, 9, 13), (3, 9, 14)), (289, (8, 9, 12), (1, 12, 12)), (290, (5, 11, 12), (0, 11, 13)), (291, (7, 11, 11), (1, 11, 13)), (293, (7, 10, 12), (4, 9, 14)), (294, (5, 10, 13), (2, 11, 13)), (297, (3, 12, 12), (8, 8, 13)), (298, (3, 8, 15), (0, 3, 17)), (299, (7, 9, 13), (3, 11, 13)), (301, (6, 11, 12), (3, 6, 16)), (302, (9, 10, 11), (5, 9, 14)), (305, (6, 10, 13), (3, 10, 14))] ++
        [(306, (8, 11, 11), (9, 9, 12)), (307, (1, 9, 15), (3, 3, 17)), (309, (7, 8, 14), (2, 7, 16)), (310, (6, 7, 15), (2, 9, 15)), (313, (5, 12, 12), (0, 12, 13)), (314, (7, 11, 12), (8, 9, 13)), (315, (5, 11, 13), (3, 9, 15)), (317, (2, 12, 13), (0, 11, 14)), (318, (7, 10, 13), (1, 11, 14)), (321, (10, 10, 11), (5, 10, 14)), (322, (3, 12, 13), (4, 9, 15)), (323, (9, 11, 11), (7, 7, 15)), (325, (9, 10, 12), (6, 8, 15)), (326, (6, 11, 13), (7, 9, 14)), (329, (8, 11, 12), (4, 12, 13)), (330, (5, 7, 16), (4, 5, 17)), (331, (9, 9, 13), (5, 9, 15)), (333, (8, 10, 13), (4, 11, 14)), (334, (3, 10, 15), (3, 6, 17)), (337, (7, 12, 12), (0, 9, 16)), (338, (5, 12, 13), (0, 13, 13)), (339, (7, 11, 13), (1, 13, 13)), (341, (8, 9, 14), (1, 12, 14)), (342, (10, 11, 11), (2, 13, 13)), (345, (7, 10, 14), (5, 8, 16)), (346, (9, 11, 12), (0, 11, 15)), (347, (3, 13, 13), (1, 11, 15)), (349, (6, 12, 13), (3, 12, 14)), (350, (9, 10, 13), (5, 10, 15)), (353, (6, 11, 14), (8, 8, 15)), (354, (8, 11, 13), (4, 13, 13)), (355, (7, 9, 15), (3, 11, 15)), (357, (1, 10, 16), (2, 8, 17)), (358, (9, 9, 14), (3, 5, 18)), (361, (6, 10, 15), (6, 6, 17)), (362, (7, 12, 13), (4, 11, 15)), (363, (11, 11, 11), (5, 13, 13)), (365, (10, 11, 12), (5, 12, 14)), (366, (7, 11, 14), (1, 13, 14)), (369, (9, 12, 12), (10, 10, 13))] ++
        [(370, (8, 9, 15), (1, 12, 15)), (371, (9, 11, 13), (5, 11, 15)), (373, (2, 12, 15), (6, 9, 16)), (374, (6, 13, 13), (3, 13, 14)), (377, (8, 12, 13), (9, 10, 14)), (378, (3, 12, 15), (1, 11, 16)), (379, (3, 9, 17), (3, 3, 19)), (381, (8, 11, 14), (4, 13, 14)), (382, (6, 11, 15), (3, 7, 18)), (385, (4, 12, 15), (5, 6, 18)), (386, (11, 11, 12), (7, 9, 16)), (387, (7, 13, 13), (9, 9, 15)), (389, (7, 12, 14), (8, 10, 15)), (390, (10, 11, 13), (5, 13, 14)), (393, (1, 14, 14), (4, 11, 16)), (394, (9, 12, 13), (5, 12, 15)), (395, (7, 11, 15), (1, 13, 15)), (397, (3, 8, 18), (0, 6, 19)), (398, (9, 11, 14), (2, 13, 15)), (401, (6, 13, 14), (3, 14, 14)), (402, (8, 13, 13), (5, 11, 16)), (405, (6, 12, 15), (7, 10, 16)), (406, (9, 10, 15), (6, 9, 17)), (409, (11, 12, 12), (3, 12, 16)), (410, (8, 11, 15), (4, 13, 15)), (411, (11, 11, 13), (1, 11, 17)), (413, (10, 12, 13), (6, 11, 16)), (414, (7, 13, 14), (5, 10, 17)), (417, (10, 11, 14), (5, 14, 14)), (418, (7, 12, 15), (9, 9, 16)), (419, (9, 13, 13), (5, 13, 15)), (421, (9, 12, 14), (0, 14, 15)), (422, (1, 14, 15), (7, 7, 18)), (425, (10, 10, 15), (2, 14, 15)), (426, (7, 11, 16), (1, 13, 16))] : List (ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))), e.1 = q ∧
        e.2.1.1 ≤ e.2.1.2.1 ∧ e.2.1.2.1 ≤ e.2.1.2.2 ∧
        e.2.1.1 ^ 2 + e.2.1.2.1 ^ 2 + e.2.1.2.2 ^ 2 = q ∧
        e.2.2.1 ≤ e.2.2.2.1 ∧ e.2.2.2.1 ≤ e.2.2.2.2 ∧
        e.2.2.1 ^ 2 + e.2.2.2.1 ^ 2 + e.2.2.2.2 ^ 2 = q ∧ e.2.1 ≠ e.2.2 := by
    decide +kernel
  obtain ⟨⟨_, ⟨a, b, c⟩, ⟨a', b', c'⟩⟩, -, -, h1, h2, h3, h4, h5, h6, hne⟩ := key m hm h4 h7 hk
  exact reps_ne_one_of_two ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩ hne

/-! ## Numbers with a square factor -/

/-- If `p^2 ∣ m` for an odd prime `p`, then `m` has two partitions: one with all parts divisible by
`p` (from Legendre applied to `m / p^2`) and one without (from the lifting lemma). -/
theorem nonsquarefree (h1 : H1) (h2 : H2) {m p : ℕ} (hp : p.Prime) (hpm : p * p ∣ m) (hm0 : 0 < m)
    (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7) : reps m ≠ 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h4 hpm
  obtain ⟨k, rfl⟩ := hpm
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hm0
    · exact h
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have hp8 : p * p % 8 = 1 := by
    have h := Nat.mod_lt p (show 8 > 0 by norm_num)
    have e : p * p % 8 = (p % 8) * (p % 8) % 8 := Nat.mul_mod p p 8
    have ho : p % 8 % 2 = 1 := by omega
    rw [e]
    interval_cases (p % 8) <;> simp_all
  have hk8 : p * p * k % 8 = k % 8 := by
    rw [Nat.mul_mod, hp8, one_mul, Nat.mod_mod]
  have hk4 : ¬ 4 ∣ k := fun h => h4 (Dvd.dvd.mul_left h _)
  have hk7 : k % 8 ≠ 7 := by omega
  obtain ⟨x, y, z, hxyz⟩ := h1 k (by
    intro a b hab
    rcases a with _ | a
    · rw [hab] at hk7; simp at hk7
    · exact hk4 ⟨4 ^ a * (8 * b + 7), by rw [hab]; ring⟩)
  obtain ⟨u, v, w, huvw, hnd⟩ := h2 p k x y z hp hp2 hk0 hxyz
  obtain ⟨a, b, c, hs, hperm⟩ := sort3 (n := p * p * k) (x := p * x) (y := p * y) (z := p * z)
    (by rw [← hxyz]; ring)
  obtain ⟨a', b', c', hs', hperm'⟩ := sort3 (n := p * p * k) (x := u) (y := v) (z := w)
    (by rw [huvw]; ring)
  refine reps_ne_one_of_two hs hs' ?_
  intro heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have hd : p ∣ a ∧ p ∣ b ∧ p ∣ c := by
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  apply hnd
  obtain ⟨da, db, dc⟩ := hd
  rcases hperm' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by assumption, by assumption, by assumption⟩

/-! ## Assembly -/

theorem forward (h1 : H1) (h2 : H2) (h3 : H3) {m : ℕ} (hm0 : 0 < m) (h4 : ¬ 4 ∣ m)
    (hr : reps m = 1) : m ∈ known := by
  by_contra hk
  by_cases h7 : m % 8 = 7
  · exact reps_ne_one_seven h7 hr
  by_cases hsmall : m < 428
  · exact small hsmall (by omega) h7 hk hr
  by_cases hsq : Squarefree m
  · obtain ⟨a, b, c, a', b', c', ha, hb, hs, ha', hb', hs', hne⟩ := h3 m hsq (by omega) h7
    exact reps_ne_one_of_two ⟨ha, hb, hs⟩ ⟨ha', hb', hs'⟩ hne hr
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hpp⟩ := hsq
    exact nonsquarefree h1 h2 hp hpp hm0 h4 h7 hr

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a094739.main := by
  intro h1 h2 h3 m
  constructor
  · rintro ⟨hm0, h4, hr⟩
    exact forward h1 h2 h3 hm0 h4 hr
  · intro hm
    exact listed hm

end OMA.R_oeis_a094739_R1
