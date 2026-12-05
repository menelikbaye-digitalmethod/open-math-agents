import OMAStatements.S_oeis_a257956

-- Problem: A257956: Row sums of A232642, when seen as a triangle read by rows.
-- Upstream: formal-conjectures statements/oeis-a257956.lean:0 (declaration OMA.S_oeis_a257956.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof sketch. Let d be the function on positive integers with d(1) = 0, d(2) = 1,
-- d(2y+1) = d(2y) + 1 and d(2y+2) = d(y) + 1 for y >= 1. One has d(x+1) <= d(x) + 1 (strong
-- induction), and from this the generation g(k+1) of A232642 is {x >= 1 : d(x) = k} and the set
-- of numbers occurring up to it is {x >= 1 : d(x) <= k} (d is the distance from 1 under
-- x -> x+1, x -> 2x+2). Hence for k >= 1 the even members of g(k+2) are the 2x+2, x in g(k+1),
-- and the odd members are the x+1, x an even member of g(k+1). With c, S the size and sum of a
-- generation and e, Es the size and sum of its even part this reads
--   c' = c + e,  S' = 2S + 2c + Es + e,  e' = c,  Es' = 2S + 2c     (from g(2) = {2,4} on),
-- a linear system with characteristic polynomial (x^2-x-1)(x^2-2x-2) = x^4-3x^3-x^2+4x+2.
-- The recurrence follows by linear arithmetic, and the g.f. from the recurrence and
-- a(0..4) = 0, 1, 6, 24, 74 by comparing coefficients.

namespace OMA.P257956
open OMA.S_oeis_a257956

def d : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | (n+3) => if n % 2 = 0 then d (n+2) + 1 else d ((n+1)/2) + 1
decreasing_by all_goals omega

lemma d_one : d 1 = 0 := by rw [d]

lemma d_two : d 2 = 1 := by rw [d]

lemma d_odd (y : ℕ) (hy : 1 ≤ y) : d (2*y+1) = d (2*y) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, y = m+1 := ⟨y-1, by omega⟩
  rw [show 2*(m+1)+1 = 2*m+3 by ring, d, if_pos (by omega), show 2*(m+1) = 2*m+2 by ring]

lemma d_dbl (y : ℕ) (hy : 1 ≤ y) : d (2*y+2) = d y + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, y = m+1 := ⟨y-1, by omega⟩
  rw [show 2*(m+1)+2 = (2*m+1)+3 by ring, d, if_neg (by omega),
    show (2*m+1+1)/2 = m+1 by omega]

lemma d_succ_le : ∀ x : ℕ, 1 ≤ x → d (x+1) ≤ d x + 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · exact le_of_eq (d_odd y (by omega))
    · rcases Nat.lt_or_ge y 1 with h0 | h1
      · have : y = 0 := by omega
        subst this
        rw [show 2*0+1+1 = 2 by norm_num, show 2*0+1 = 1 by norm_num, d_one, d_two]
      · rw [show 2*y+1+1 = 2*y+2 by ring, d_dbl y h1, d_odd y h1]
        rcases Nat.lt_or_ge y 2 with h2 | h2
        · have : y = 1 := by omega
          subst this
          rw [d_one]; omega
        · obtain ⟨z, rfl⟩ : ∃ z, y = z+1 := ⟨y-1, by omega⟩
          have h := ih z (by omega) (by omega)
          rw [show 2*(z+1) = 2*z+2 by ring, d_dbl z (by omega)]
          omega

lemma child_iff (k x : ℕ) :
    (((∃ y, (1 ≤ y ∧ d y = k) ∧ y + 1 = x) ∨ (∃ y, (1 ≤ y ∧ d y = k) ∧ 2*y+2 = x)) ∧
      ¬(1 ≤ x ∧ d x ≤ k)) ↔ (1 ≤ x ∧ d x = k+1) := by
  constructor
  · rintro ⟨⟨y, ⟨hy, hd⟩, rfl⟩ | ⟨y, ⟨hy, hd⟩, rfl⟩, hn⟩
    · have := d_succ_le y hy
      refine ⟨by omega, ?_⟩
      by_contra hc
      exact hn ⟨by omega, by omega⟩
    · exact ⟨by omega, by rw [d_dbl y hy, hd]⟩
  · rintro ⟨hx, hd⟩
    refine ⟨?_, fun h => by omega⟩
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · rcases Nat.lt_or_ge y 2 with h2 | h2
      · have : y = 1 := by omega
        subst this
        rw [show 2*1 = 2 by norm_num, d_two] at hd
        exact Or.inl ⟨1, ⟨le_refl 1, by rw [d_one]; omega⟩, rfl⟩
      · obtain ⟨z, rfl⟩ : ∃ z, y = z+1 := ⟨y-1, by omega⟩
        rw [show 2*(z+1) = 2*z+2 by ring, d_dbl z (by omega)] at hd
        exact Or.inr ⟨z, ⟨by omega, by omega⟩, by ring⟩
    · rcases Nat.lt_or_ge y 1 with h1 | h1
      · have : y = 0 := by omega
        subst this
        rw [show 2*0+1 = 1 by norm_num, d_one] at hd
        omega
      · rw [d_odd y h1] at hd
        exact Or.inl ⟨2*y, ⟨by omega, by omega⟩, rfl⟩

lemma mem_children (s : Finset ℕ) (x : ℕ) :
    x ∈ children s ↔ ((∃ y, y ∈ s ∧ y + 1 = x) ∨ (∃ y, y ∈ s ∧ 2*y+2 = x)) := by
  simp only [children, Finset.mem_union, Finset.mem_image]

lemma rows_succ (n : ℕ) : rows (n+2) = (children (rows (n + 1)).1 \ (rows (n + 1)).2,
      (rows (n + 1)).2 ∪ children (rows (n + 1)).1) := by
  rw [rows]

lemma mem_rows (k : ℕ) : (∀ x, x ∈ (rows (k+1)).1 ↔ (1 ≤ x ∧ d x = k)) ∧
    (∀ x, x ∈ (rows (k+1)).2 ↔ (1 ≤ x ∧ d x ≤ k)) := by
  induction k with
  | zero =>
    have key : ∀ x, x ∈ ({1} : Finset ℕ) ↔ (1 ≤ x ∧ d x = 0) := by
      intro x
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨le_refl 1, d_one⟩
      · rintro ⟨hx, hd⟩
        by_contra hne
        have h := (child_iff 0 x).1
        rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
        · rcases Nat.lt_or_ge y 2 with h2 | h2
          · have : y = 1 := by omega
            subst this
            rw [show 2*1 = 2 by norm_num, d_two] at hd
            omega
          · obtain ⟨z, rfl⟩ : ∃ z, y = z+1 := ⟨y-1, by omega⟩
            rw [show 2*(z+1) = 2*z+2 by ring, d_dbl z (by omega)] at hd
            omega
        · rw [d_odd y (by omega)] at hd
          omega
    constructor
    · intro x
      rw [show (rows (0+1)).1 = ({1} : Finset ℕ) by rw [rows]]
      exact key x
    · intro x
      rw [show (rows (0+1)).2 = ({1} : Finset ℕ) by rw [rows]]
      rw [key x, Nat.le_zero]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hc : ∀ x, x ∈ children (rows (k+1)).1 ↔
        ((∃ y, (1 ≤ y ∧ d y = k) ∧ y + 1 = x) ∨ (∃ y, (1 ≤ y ∧ d y = k) ∧ 2*y+2 = x)) := by
      intro x
      rw [mem_children]
      simp only [ih1]
    constructor
    · intro x
      rw [show k+1+1 = k+2 by ring, rows_succ, Finset.mem_sdiff, hc, ih2]
      exact child_iff k x
    · intro x
      rw [show k+1+1 = k+2 by ring, rows_succ, Finset.mem_union, hc, ih2]
      constructor
      · rintro (⟨hx, hd⟩ | h)
        · exact ⟨hx, by omega⟩
        · rcases h with ⟨y, ⟨hy, hd⟩, rfl⟩ | ⟨y, ⟨hy, hd⟩, rfl⟩
          · have := d_succ_le y hy
            exact ⟨by omega, by omega⟩
          · exact ⟨by omega, by rw [d_dbl y hy, hd]⟩
      · rintro ⟨hx, hd⟩
        rcases Nat.lt_or_ge k (d x) with h | h
        · exact Or.inr ((child_iff k x).2 ⟨hx, by omega⟩).1
        · exact Or.inl ⟨hx, h⟩

def G (k : ℕ) : Finset ℕ := (rows (k+1)).1

def E (k : ℕ) : Finset ℕ := (G k).filter (fun x => x % 2 = 0)

lemma mem_G (k x : ℕ) : x ∈ G k ↔ (1 ≤ x ∧ d x = k) := (mem_rows k).1 x

lemma mem_E (k x : ℕ) : x ∈ E k ↔ ((1 ≤ x ∧ d x = k) ∧ x % 2 = 0) := by
  rw [E, Finset.mem_filter, mem_G]

lemma E_succ (k : ℕ) (hk : 1 ≤ k) : E (k+1) = (G k).image (fun x => 2*x+2) := by
  ext x
  rw [mem_E, Finset.mem_image]
  constructor
  · rintro ⟨⟨hx, hd⟩, he⟩
    obtain ⟨y, rfl⟩ : ∃ y, x = 2*y := ⟨x/2, by omega⟩
    rcases Nat.lt_or_ge y 2 with h2 | h2
    · have : y = 1 := by omega
      subst this
      rw [show 2*1 = 2 by norm_num, d_two] at hd
      omega
    · obtain ⟨z, rfl⟩ : ∃ z, y = z+1 := ⟨y-1, by omega⟩
      rw [show 2*(z+1) = 2*z+2 by ring, d_dbl z (by omega)] at hd
      exact ⟨z, (mem_G k z).2 ⟨by omega, by omega⟩, by ring⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy1, hd⟩ := (mem_G k y).1 hy
    exact ⟨⟨by omega, by rw [d_dbl y hy1, hd]⟩, by omega⟩

lemma G_succ (k : ℕ) (hk : 1 ≤ k) :
    G (k+1) = (G k).image (fun x => 2*x+2) ∪ (E k).image (fun x => x+1) := by
  ext x
  rw [Finset.mem_union, ← E_succ k hk, mem_E, mem_G, Finset.mem_image]
  constructor
  · rintro ⟨hx, hd⟩
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · exact Or.inl ⟨⟨hx, hd⟩, by omega⟩
    · rcases Nat.lt_or_ge y 1 with h1 | h1
      · have : y = 0 := by omega
        subst this
        rw [show 2*0+1 = 1 by norm_num, d_one] at hd
        omega
      · rw [d_odd y h1] at hd
        exact Or.inr ⟨2*y, (mem_E k (2*y)).2 ⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩
  · rintro (⟨h, _⟩ | ⟨y, hy, rfl⟩)
    · exact h
    · obtain ⟨⟨hy1, hd⟩, he⟩ := (mem_E k y).1 hy
      obtain ⟨z, rfl⟩ : ∃ z, y = 2*z := ⟨y/2, by omega⟩
      exact ⟨by omega, by rw [d_odd z (by omega), hd]⟩

def c (k : ℕ) : ℕ := (G k).card
def S (k : ℕ) : ℕ := ∑ x ∈ G k, x
def e (k : ℕ) : ℕ := (E k).card
def Es (k : ℕ) : ℕ := ∑ x ∈ E k, x

lemma inj_dbl : Function.Injective (fun x : ℕ => 2*x+2) := by
  intro p q h
  simp only at h
  omega

lemma inj_succ : Function.Injective (fun x : ℕ => x+1) := by
  intro p q h
  simp only at h
  omega

lemma trans (k : ℕ) (hk : 1 ≤ k) : c (k+1) = c k + e k ∧
    S (k+1) = 2 * S k + 2 * c k + Es k + e k ∧ e (k+1) = c k ∧
    Es (k+1) = 2 * S k + 2 * c k := by
  have hdis : Disjoint ((G k).image (fun x => 2*x+2)) ((E k).image (fun x => x+1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨p, _, rfl⟩ := h1
    obtain ⟨q, hq, hpq⟩ := h2
    have := ((mem_E k q).1 hq).2
    omega
  have s1 : ∑ x ∈ (G k).image (fun x => 2*x+2), x = 2 * S k + 2 * c k := by
    rw [Finset.sum_image (fun p _ q _ h => inj_dbl h), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, S, c]
    ring
  have s2 : ∑ x ∈ (E k).image (fun x => x+1), x = Es k + e k := by
    rw [Finset.sum_image (fun p _ q _ h => inj_succ h), Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, Es, e]
    ring
  have c1 : ((G k).image (fun x => 2*x+2)).card = c k :=
    Finset.card_image_of_injective _ inj_dbl
  have c2 : ((E k).image (fun x => x+1)).card = e k :=
    Finset.card_image_of_injective _ inj_succ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [c, G_succ k hk, Finset.card_union_of_disjoint hdis, c1, c2]
  · rw [S, G_succ k hk, Finset.sum_union hdis, s1, s2]
    ring
  · rw [e, E_succ k hk, c1]
  · rw [Es, E_succ k hk, s1]

lemma G_zero : G 0 = {1} := by
  rw [G, rows]

lemma G_one : G 1 = {2, 4} := by
  rw [G, rows_succ 0, show (rows (0+1)) = (({1} : Finset ℕ), ({1} : Finset ℕ)) by rw [rows]]
  decide

lemma E_one : E 1 = {2, 4} := by
  rw [E, G_one]
  decide

lemma base : S 0 = 1 ∧ c 1 = 2 ∧ S 1 = 6 ∧ e 1 = 2 ∧ Es 1 = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [S, G_zero]; decide
  · rw [c, G_one]; decide
  · rw [S, G_one]; decide
  · rw [e, E_one]; decide
  · rw [Es, E_one]; decide

lemma a_succ (k : ℕ) : a (k+1) = S k := rfl

lemma a_zero : a 0 = 0 := by
  rw [a, rows]; rfl

lemma Srec (m : ℕ) : S (m+4) + 4 * S (m+1) + 2 * S m = 3 * S (m+3) + S (m+2) := by
  have t1 := trans (m+1) (by omega)
  have t2 := trans (m+2) (by omega)
  have t3 := trans (m+3) (by omega)
  rw [show m+1+1 = m+2 by ring] at t1
  rw [show m+2+1 = m+3 by ring] at t2
  rw [show m+3+1 = m+4 by ring] at t3
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have b := base
    rw [show 0+1 = 1 by norm_num] at t1 ⊢
    rw [show 0+2 = 2 by norm_num] at t1 t2 ⊢
    rw [show 0+3 = 3 by norm_num] at t2 t3 ⊢
    rw [show 0+4 = 4 by norm_num] at t3 ⊢
    omega
  · have t0 := trans m hm
    omega

end OMA.P257956

open OMA.S_oeis_a257956 OMA.P257956 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a257956.main := by
  have b := base
  have u1 := trans 1 (le_refl 1)
  have u2 := trans 2 (by omega)
  rw [show 1+1 = 2 by norm_num] at u1
  rw [show 2+1 = 3 by norm_num] at u2
  have a1 : a 1 = 1 := by rw [show 1 = 0+1 by norm_num, a_succ]; exact b.1
  have a2 : a 2 = 6 := by rw [show 2 = 1+1 by norm_num, a_succ]; exact b.2.2.1
  have a3 : a 3 = 24 := by rw [show 3 = 2+1 by norm_num, a_succ]; omega
  have a4 : a 4 = 74 := by rw [show 4 = 3+1 by norm_num, a_succ]; omega
  have rc : ∀ m : ℕ, (a (m+5) : ℤ) =
      3 * a (m+4) + a (m+3) - 4 * a (m+2) - 2 * a (m+1) := by
    intro m
    have h := Srec m
    rw [a_succ (m+4), a_succ (m+3), a_succ (m+2), a_succ (m+1), a_succ m]
    omega
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+5 := ⟨n-5, by omega⟩
    exact rc m
  · have h2 : (2 : PowerSeries ℤ) = C 2 := (map_ofNat C 2).symm
    have h3 : (3 : PowerSeries ℤ) = C 3 := (map_ofNat C 3).symm
    have h5 : (5 : PowerSeries ℤ) = C 5 := (map_ofNat C 5).symm
    have hL : ∀ A : PowerSeries ℤ, A * ((X ^ 2 + X - 1) * (2 * X ^ 2 + 2 * X - 1)) =
        A - C 3 * (X^1 * A) - X^2 * A + C 4 * (X^3 * A) + C 2 * (X^4 * A) := by
      intro A
      rw [← h3, ← h2, show (C 4 : PowerSeries ℤ) = 4 from map_ofNat C 4]; ring
    have hR : (X * (5 * X ^ 2 + 3 * X + 1) : PowerSeries ℤ) =
        X^1 + C 3 * X^2 + C 5 * X^3 := by
      rw [← h3, ← h5]; ring
    rw [hL, hR]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
    rcases n with _ | _ | _ | _ | _ | m
    · simp [a_zero]
    · simp [a_zero, a1]
    · simp [a_zero, a1, a2]
    · simp [a_zero, a1, a2, a3]
    · simp [a_zero, a1, a2, a3, a4]
    · have r := rc m
      simp
      linarith
