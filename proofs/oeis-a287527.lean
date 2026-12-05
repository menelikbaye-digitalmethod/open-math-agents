import OMAStatements.S_oeis_a287527
import Mathlib

/-!
Proof for A287527, following Dekking's description in A287372. With sigma : 1 -> 2, 2 -> 3,
3 -> 2112 and the blocks delta(1) = 00, delta(2) = 1000, delta(3) = 0001000, one pass of the
string replacement maps delta(w) to delta(sigma(w)), so iterate k is delta(sigma^k(1)). Let rho be
the real root of u^3 = 2u + 2 (the Perron root of sigma) and c = rho^2 - 2. The letter weight
Psi = L * (number of 0s) - Z * (number of letters) of the decorated word, with Z = 4 + 3 rho^2 +
6 rho and L = 4 + 4 rho^2 + 7 rho, satisfies Psi(sigma^2 w) = - rho Psi(sigma w) - c Psi(w), so
the positive definite form G(w) = Q(Psi(sigma w), Psi(w)), Q(x, y) = x^2 + rho x y + c y^2, obeys
G(sigma w) = c G(w). A prefix of sigma^3(l) is sigma^3 of a prefix at most a quarter as long plus
at most 10 letters, which gives G of a prefix of length below 4^J at most 10^6 (3^J - 1). So the
number of 0s among the first p letters is p Z / L + o(p), and a(n)/n tends to m = L / Z, which
lies in [1.20, 1.21). Finally n <= a(n) <= 2n, as two letters 1 are never adjacent.
-/

namespace OMA.P_oeis_a287527

open OMA.S_oeis_a287527 Filter Topology

/-- Dekking's morphism 1 -> 2, 2 -> 3, 3 -> 2112 (every letter other than 1, 2 acts as 3). -/
def σ : ℕ → List ℕ
  | 1 => [2]
  | 2 => [3]
  | _ => [2, 1, 1, 2]

/-- The decoration 1 -> 00, 2 -> 1000, 3 -> 0001000. -/
def δ : ℕ → List ℕ
  | 1 => [0, 0]
  | 2 => [1, 0, 0, 0]
  | _ => [0, 0, 0, 1, 0, 0, 0]

/-- sigma applied to a word. -/
def s (l : List ℕ) : List ℕ := l.flatMap σ

/-- sigma^3 on letters. -/
def T : ℕ → List ℕ
  | 1 => [2, 1, 1, 2]
  | 2 => [3, 2, 2, 3]
  | _ => [2, 1, 1, 2, 3, 3, 2, 1, 1, 2]

/-- Iterates of sigma on the word 1. -/
def h : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => s (h k)

theorem step_δ (x : ℕ) (l : List ℕ) : step (δ x ++ l) = (σ x).flatMap δ ++ step l := by
  rcases x with _ | _ | _ | x <;> rfl

theorem step_flat (l : List ℕ) : step (l.flatMap δ) = (s l).flatMap δ := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, step_δ, ih]
    simp [s, List.flatMap_cons, List.flatMap_append]

theorem iter_eq (k : ℕ) : iter k = (h k).flatMap δ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, ih, step_flat]; rfl

theorem sss (l : List ℕ) : s (s (s l)) = l.flatMap T := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : s (s (σ x)) = T x := by rcases x with _ | _ | _ | x <;> rfl
    simp only [s] at ih hx ⊢
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append, hx, ih, List.flatMap_cons]

theorem len_s (l : List ℕ) : l.length ≤ (s l).length := by
  induction l with
  | nil => simp [s]
  | cons x l ih =>
    have : 1 ≤ (σ x).length := by rcases x with _ | _ | _ | x <;> simp [σ]
    simp only [s] at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem len_h (k : ℕ) : 1 ≤ (h k).length := by
  induction k with
  | zero => simp [h]
  | succ k ih => exact ih.trans (len_s _)

theorem len_sδ (l : List ℕ) : (l.flatMap δ).length + l.length ≤ ((s l).flatMap δ).length := by
  induction l with
  | nil => simp [s]
  | cons x l ih =>
    have : (δ x).length + 1 ≤ ((σ x).flatMap δ).length := by
      rcases x with _ | _ | _ | x <;> simp [σ, δ]
    simp only [s] at ih ⊢
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons]
    omega

theorem len_iter (k : ℕ) : k + 2 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have h1 := len_sδ (h k)
    have h2 := len_h k
    rw [iter_eq] at ih ⊢
    show k + 1 + 2 ≤ ((s (h k)).flatMap δ).length
    omega

theorem flatMap_prefix {g : ℕ → List ℕ} {l1 l2 : List ℕ} (hp : l1 <+: l2) :
    l1.flatMap g <+: l2.flatMap g := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem h_step (k : ℕ) : h (2 * k + 2) <+: h (2 * (k + 1) + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring,
      show 2 * (k + 1 + 1) + 2 = 2 * (k + 1) + 2 + 1 + 1 by ring]
    exact flatMap_prefix (flatMap_prefix ih)

theorem iter_step (k : ℕ) : iter (2 * k) <+: iter (2 * (k + 1)) := by
  rcases k with _ | k
  · exact ⟨[0, 1, 0, 0, 0], rfl⟩
  · rw [iter_eq, iter_eq, show 2 * (k + 1) = 2 * k + 2 by ring]
    exact flatMap_prefix (h_step k)

theorem iter_chain (k d : ℕ) : iter (2 * k) <+: iter (2 * (k + d)) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (iter_step (k + d))

theorem W_eq (i K : ℕ) (hK : i + 1 ≤ K) : W i = (iter (2 * K)).getD i 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, K = i + 1 + d := ⟨K - (i + 1), by omega⟩
  obtain ⟨t, ht⟩ := iter_chain (i + 1) d
  unfold W
  rw [← ht]
  exact (List.getD_append _ _ _ _ (by have := len_iter (2 * (i + 1)); omega)).symm

/-! ## No two adjacent letters 1 -/

/-- No two adjacent letters are both nonzero (read with default 0). -/
def NZ (w : List ℕ) : Prop := ∀ i, w.getD i 0 = 0 ∨ w.getD (i + 1) 0 = 0

theorem NZ_nil : NZ [] := fun i => Or.inl (by simp)

theorem NZ_cons (x : ℕ) (w : List ℕ) (hw : NZ w) : NZ (δ x ++ w) := by
  intro i
  have h0 := hw 0
  rcases x with _ | _ | _ | x
  · rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [δ] <;> try exact hw _
  · rcases i with _ | _ | i <;> simp [δ] <;> try exact hw _
  · rcases i with _ | _ | _ | _ | i <;> simp [δ] <;> try exact hw _
  · rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [δ] <;> try exact hw _

theorem NZ_flat (l : List ℕ) : NZ (l.flatMap δ) := by
  induction l with
  | nil => exact NZ_nil
  | cons x l ih => rw [List.flatMap_cons]; exact NZ_cons x _ ih

theorem W_adj (i : ℕ) : W i = 0 ∨ W (i + 1) = 0 := by
  rw [W_eq i (i + 2) (by omega), W_eq (i + 1) (i + 2) (by omega), iter_eq]
  exact NZ_flat _ i

/-! ## The Perron root -/

theorem ex_ρ : ∃ r : ℝ, 1.769 < r ∧ r < 1.770 ∧ r ^ 3 = 2 * r + 2 := by
  have hc : ContinuousOn (fun u : ℝ => u ^ 3 - 2 * u - 2) (Set.Icc 1.769 1.770) :=
    (by fun_prop : Continuous (fun u : ℝ => u ^ 3 - 2 * u - 2)).continuousOn
  have hI := intermediate_value_Ioo (by norm_num : (1.769 : ℝ) ≤ 1.770) hc
  have h0 : (0 : ℝ) ∈ Set.Ioo ((fun u : ℝ => u ^ 3 - 2 * u - 2) 1.769)
      ((fun u : ℝ => u ^ 3 - 2 * u - 2) 1.770) := by
    simp only [Set.mem_Ioo]; norm_num
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ := hI h0
  exact ⟨r, h1, h2, by simp only at hr; linarith⟩

/-- The Perron root of sigma: the real root of u^3 = 2u + 2. -/
noncomputable def ρ : ℝ := Classical.choose ex_ρ

theorem ρ_lo : 1.769 < ρ := (Classical.choose_spec ex_ρ).1
theorem ρ_hi : ρ < 1.770 := (Classical.choose_spec ex_ρ).2.1
theorem ρ_eq : ρ ^ 3 = 2 * ρ + 2 := (Classical.choose_spec ex_ρ).2.2

/-- The constant term of the quadratic factor. -/
noncomputable def c : ℝ := ρ ^ 2 - 2

/-- Weighted number of zeros. -/
noncomputable def Lr : ℝ := 4 + 4 * ρ ^ 2 + 7 * ρ

/-- Weighted number of letters. -/
noncomputable def Z : ℝ := 4 + 3 * ρ ^ 2 + 6 * ρ

theorem c_lo : 1.129 < c := by unfold c; nlinarith [ρ_lo, ρ_hi]
theorem c_hi : c < 1.133 := by unfold c; nlinarith [ρ_lo, ρ_hi]

theorem c3 : c ^ 3 ≤ 3 / 2 := by
  have h0 := c_lo; have h1 := c_hi
  have : c ^ 3 ≤ 1.133 ^ 3 := pow_le_pow_left₀ (by linarith) h1.le 3
  norm_num at this; linarith

theorem Z_pos : 0 < Z := by unfold Z; nlinarith [ρ_lo]
theorem Z_hi : Z ≤ 25 := by unfold Z; nlinarith [ρ_lo, ρ_hi]

/-! ## Weights -/

/-- Weight of a letter of the 0/1 word. -/
noncomputable def ω (x : ℕ) : ℝ := (if x = 0 then Lr else 0) - Z

/-- Weight of a 0/1 word. -/
noncomputable def ψ (w : List ℕ) : ℝ := (w.map ω).sum

theorem ψ_append (l1 l2 : List ℕ) : ψ (l1 ++ l2) = ψ l1 + ψ l2 := by simp [ψ]

theorem ω_abs (x : ℕ) : |ω x| ≤ 25 := by
  have := Z_hi; have := Z_pos
  have hL : Lr - Z ≤ 5 := by unfold Lr Z; nlinarith [ρ_lo, ρ_hi]
  have hL' : 0 ≤ Lr - Z := by unfold Lr Z; nlinarith [ρ_lo, ρ_hi]
  unfold ω
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem ψ_abs (w : List ℕ) : |ψ w| ≤ 25 * w.length := by
  induction w with
  | nil => simp [ψ]
  | cons x w ih =>
    have e : ψ (x :: w) = ω x + ψ w := by simp [ψ]
    rw [e, List.length_cons]
    have := abs_add_le (ω x) (ψ w)
    have := ω_abs x
    push_cast; linarith

/-- Weight of a word over the letters of sigma, through the decoration. -/
noncomputable def Ψ (l : List ℕ) : ℝ := ψ (l.flatMap δ)

theorem Ψ_append (l1 l2 : List ℕ) : Ψ (l1 ++ l2) = Ψ l1 + Ψ l2 := by
  simp [Ψ, List.flatMap_append, ψ_append]

theorem Ψ_cons (x : ℕ) (l : List ℕ) : Ψ (x :: l) = Ψ [x] + Ψ l := by
  rw [show x :: l = [x] ++ l from rfl, Ψ_append]

theorem Ψ1 : Ψ [1] = 2 * (ρ ^ 2 + ρ) := by
  simp [Ψ, ψ, δ, ω]; unfold Lr Z; ring
theorem Ψ2 : Ψ [2] = -4 - 3 * ρ := by
  simp [Ψ, ψ, δ, ω]; unfold Lr Z; ring
theorem Ψ3 (x : ℕ) (h1 : x ≠ 1) (h2 : x ≠ 2) : Ψ [x] = 3 * ρ ^ 2 - 4 := by
  have : δ x = [0, 0, 0, 1, 0, 0, 0] := by
    rcases x with _ | _ | _ | x
    · rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
    · rfl
  simp [Ψ, ψ, this, ω]; unfold Lr Z; ring

theorem Ψ_abs1 (x : ℕ) : |Ψ [x]| ≤ 10 := by
  have := ρ_lo; have := ρ_hi
  by_cases h1 : x = 1
  · subst h1; rw [Ψ1, abs_le]; constructor <;> nlinarith
  by_cases h2 : x = 2
  · subst h2; rw [Ψ2, abs_le]; constructor <;> nlinarith
  rw [Ψ3 x h1 h2, abs_le]; constructor <;> nlinarith

theorem Ψ_abs (l : List ℕ) : |Ψ l| ≤ 10 * l.length := by
  induction l with
  | nil => simp [Ψ, ψ]
  | cons x l ih =>
    rw [Ψ_cons, List.length_cons]
    have := abs_add_le (Ψ [x]) (Ψ l)
    have := Ψ_abs1 x
    push_cast; linarith

theorem Ψ_s_single (x : ℕ) : Ψ (s [x]) = Ψ (σ x) := by simp [s]

theorem rec1 (x : ℕ) : Ψ (s (s [x])) = -ρ * Ψ (s [x]) - c * Ψ [x] := by
  have hρ := ρ_eq
  rcases x with _ | _ | _ | x
  · have e1 : s (s [0]) = [3] ++ [2] ++ [2] ++ [3] := rfl
    have e2 : s [0] = [2] ++ [1] ++ [1] ++ [2] := rfl
    rw [e1, e2, Ψ_append, Ψ_append, Ψ_append, Ψ_append, Ψ_append, Ψ_append,
      Ψ3 3 (by decide) (by decide), Ψ3 0 (by decide) (by decide), Ψ1, Ψ2]
    unfold c; linear_combination (3 * ρ + 4) * hρ
  · have e1 : s (s [1]) = [3] := rfl
    have e2 : s [1] = [2] := rfl
    rw [e1, e2, Ψ3 3 (by decide) (by decide), Ψ1, Ψ2]
    unfold c; linear_combination (2 * ρ + 2) * hρ
  · have e1 : s (s [2]) = [2] ++ [1] ++ [1] ++ [2] := rfl
    have e2 : s [2] = [3] := rfl
    rw [e1, e2, Ψ_append, Ψ_append, Ψ_append, Ψ3 3 (by decide) (by decide), Ψ1, Ψ2]
    unfold c; ring
  · have e1 : s (s [x + 3]) = [3] ++ [2] ++ [2] ++ [3] := rfl
    have e2 : s [x + 3] = [2] ++ [1] ++ [1] ++ [2] := rfl
    rw [e1, e2, Ψ_append, Ψ_append, Ψ_append, Ψ_append, Ψ_append, Ψ_append,
      Ψ3 3 (by decide) (by decide), Ψ3 (x + 3) (by omega) (by omega), Ψ1, Ψ2]
    unfold c; linear_combination (3 * ρ + 4) * hρ

theorem s_cons (x : ℕ) (l : List ℕ) : s (x :: l) = s [x] ++ s l := by
  simp [s, List.flatMap_cons]

theorem s_append (l1 l2 : List ℕ) : s (l1 ++ l2) = s l1 ++ s l2 := by
  simp [s, List.flatMap_append]

theorem rec2 (l : List ℕ) : Ψ (s (s l)) = -ρ * Ψ (s l) - c * Ψ l := by
  induction l with
  | nil => simp [s, Ψ, ψ]
  | cons x l ih =>
    rw [s_cons, s_append, Ψ_append, Ψ_append, Ψ_cons, ih, rec1]
    ring

/-- The quadratic form. -/
noncomputable def Q (x y : ℝ) : ℝ := x ^ 2 + ρ * x * y + c * y ^ 2

theorem Q_ge (x y : ℝ) : y ^ 2 / 3 ≤ Q x y := by
  have hq : c - ρ ^ 2 / 4 ≥ 1 / 3 := by unfold c; nlinarith [ρ_lo, ρ_hi]
  have : Q x y = (x + ρ * y / 2) ^ 2 + (c - ρ ^ 2 / 4) * y ^ 2 := by unfold Q; ring
  rw [this]
  nlinarith [sq_nonneg (x + ρ * y / 2), sq_nonneg y]

theorem Q_nonneg (x y : ℝ) : 0 ≤ Q x y := le_trans (by positivity) (Q_ge x y)

theorem Q_add (x y u v : ℝ) : Q (x + u) (y + v) ≤ 2 * Q x y + 2 * Q u v := by
  have := Q_nonneg (x - u) (y - v)
  unfold Q at *; nlinarith

theorem Q_le (x y : ℝ) : Q x y ≤ 3 * (x ^ 2 + y ^ 2) := by
  have h1 := ρ_lo; have h2 := ρ_hi; have h3 := c_hi
  unfold Q
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg y]

/-- The quadratic weight of a word. -/
noncomputable def G (l : List ℕ) : ℝ := Q (Ψ (s l)) (Ψ l)

theorem G_s (l : List ℕ) : G (s l) = c * G l := by
  unfold G Q; rw [rec2]; ring

theorem G_sss (l : List ℕ) : G (l.flatMap T) = c ^ 3 * G l := by
  rw [← sss, G_s, G_s, G_s]; ring

theorem G_append (l1 l2 : List ℕ) : G (l1 ++ l2) ≤ 2 * G l1 + 2 * G l2 := by
  unfold G; rw [s_append, Ψ_append, Ψ_append]; exact Q_add _ _ _ _

theorem len_s4 (l : List ℕ) : (s l).length ≤ 4 * l.length := by
  induction l with
  | nil => simp [s]
  | cons x l ih =>
    have : (σ x).length ≤ 4 := by rcases x with _ | _ | _ | x <;> simp [σ]
    simp only [s] at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem G_short (l : List ℕ) (hl : l.length ≤ 10) : G l ≤ 510000 := by
  unfold G
  have h1 := Ψ_abs l
  have h2 := Ψ_abs (s l)
  have h3 : ((s l).length : ℝ) ≤ 40 := by
    have := len_s4 l; exact_mod_cast (show (s l).length ≤ 40 by omega)
  have h4 : (l.length : ℝ) ≤ 10 := by exact_mod_cast hl
  have e1 : Ψ (s l) ^ 2 ≤ 400 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have e2 : Ψ l ^ 2 ≤ 100 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have := Q_le (Ψ (s l)) (Ψ l)
  nlinarith

/-! ## Prefixes -/

theorem decomp (f : ℕ → List ℕ) (d E : ℕ) (hd : ∀ x, d ≤ (f x).length)
    (hE : ∀ x, (f x).length ≤ E) (l : List ℕ) (n : ℕ) :
    ∃ m r, d * m ≤ n ∧ r.length ≤ E ∧ (l.flatMap f).take n = (l.take m).flatMap f ++ r := by
  induction l generalizing n with
  | nil => exact ⟨0, [], by omega, by simp, by simp⟩
  | cons x l ih =>
    rw [List.flatMap_cons, List.take_append]
    by_cases hn : n ≤ (f x).length
    · refine ⟨0, (f x).take n, by omega, ?_, ?_⟩
      · rw [List.length_take]; have := hE x; omega
      · rw [show n - (f x).length = 0 by omega]; simp
    · obtain ⟨m, r, hm, hr, he⟩ := ih (n - (f x).length)
      refine ⟨m + 1, r, ?_, hr, ?_⟩
      · have := hd x; rw [Nat.mul_succ]; omega
      · rw [List.take_of_length_le (by omega), he, List.take_succ_cons, List.flatMap_cons,
          List.append_assoc]

/-- The bound function. -/
noncomputable def B (J : ℕ) : ℝ := 10 ^ 6 * ((3 : ℝ) ^ J - 1)

theorem B_nonneg (J : ℕ) : 0 ≤ B J := by
  unfold B; have : (1 : ℝ) ≤ 3 ^ J := one_le_pow₀ (by norm_num); nlinarith

theorem B_succ (J : ℕ) : B (J + 1) = 3 * B J + 2 * 10 ^ 6 := by unfold B; rw [pow_succ]; ring

theorem bound (k : ℕ) : ∀ J n, n < 4 ^ J → G ((h k).take n) ≤ B J := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro J n hn
    rcases J with _ | J
    · rw [show n = 0 by simpa using hn]; simp [G, Q, s, Ψ, ψ, B]
    rw [B_succ]
    have hB := B_nonneg J
    by_cases hk : k < 3
    · have hl : (h k).length = 1 := by
        interval_cases k <;> rfl
      have := G_short ((h k).take n) (by rw [List.length_take]; omega)
      linarith
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      have hT : h (k' + 3) = (h k').flatMap T := by rw [← sss]; rfl
      obtain ⟨m, r, hm, hr, he⟩ := decomp T 4 10
        (fun x => by rcases x with _ | _ | _ | x <;> simp [T])
        (fun x => by rcases x with _ | _ | _ | x <;> simp [T]) (h k') n
      rw [hT, he]
      have hm' : m < 4 ^ J := by rw [pow_succ] at hn; omega
      have h1 := ih k' (by omega) J m hm'
      have h2 := G_append ((List.take m (h k')).flatMap T) r
      have h3 := G_short r hr
      rw [G_sss] at h2
      have h4 : c ^ 3 * G (List.take m (h k')) ≤ 3 / 2 * B J := by
        have := c3
        have : 0 ≤ G (List.take m (h k')) := Q_nonneg _ _
        have : 0 ≤ c ^ 3 := by have := c_lo; positivity
        nlinarith
      linarith

/-! ## Counting zeros -/

/-- Number of zeros among W 0, ..., W (p - 1). -/
def N0 (p : ℕ) : ℕ := Nat.count (fun i => W i = 0) p

theorem cnt (L : List ℕ) (p : ℕ) (hlen : p ≤ L.length) (hw : ∀ i, i < p → W i = L.getD i 0) :
    ψ (L.take p) = Lr * N0 p - Z * p := by
  induction p with
  | zero => simp [ψ, N0]
  | succ p ih =>
    have ih' := ih (by omega) (fun i hi => hw i (by omega))
    have hx : L[p]? = some (L.getD p 0) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
    have hc := hw p (by omega)
    have hN : N0 (p + 1) = N0 p + if W p = 0 then 1 else 0 := by
      unfold N0; rw [Nat.count_succ]
    rw [List.take_add_one, ψ_append, ih', hx, hN, hc]
    simp only [Option.toList_some]
    generalize L.getD p 0 = x
    by_cases h0 : x = 0
    · simp [ψ, ω, h0]; ring
    · simp [ψ, ω, h0]; ring

theorem disc (p : ℕ) (hp : 1 ≤ p) :
    |Lr * N0 p - Z * p| ≤ 3 * 10 ^ 6 * (3 / 2 : ℝ) ^ Nat.log 4 p + 2 ^ Nat.log 4 p + 175 := by
  set K := p + 1
  have hl := len_iter (2 * K)
  rw [← cnt (iter (2 * K)) p (by omega) (fun i hi => W_eq i K (by omega)), iter_eq]
  obtain ⟨m, r, hm, hr, he⟩ := decomp δ 2 7
    (fun x => by rcases x with _ | _ | _ | x <;> simp [δ])
    (fun x => by rcases x with _ | _ | _ | x <;> simp [δ]) (h (2 * K)) p
  rw [he, ψ_append]
  set L := Nat.log 4 p
  have hpL : p < 4 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hb := bound (2 * K) (L + 1) m (by omega)
  have hG := Q_ge (Ψ (s ((h (2 * K)).take m))) (Ψ ((h (2 * K)).take m))
  have hr' : |ψ r| ≤ 175 := by
    have := ψ_abs r
    have : (r.length : ℝ) ≤ 7 := by exact_mod_cast hr
    linarith
  set X := ψ (((h (2 * K)).take m).flatMap δ)
  have hX : X ^ 2 ≤ 9 * 10 ^ 6 * 3 ^ L := by
    have : X = Ψ ((h (2 * K)).take m) := rfl
    rw [this]
    unfold G at hb
    unfold B at hb
    rw [show (3 : ℝ) ^ (L + 1) = 3 ^ L * 3 from pow_succ _ _] at hb
    have : (0 : ℝ) ≤ 3 ^ L := by positivity
    nlinarith
  set u : ℝ := (3 / 2) ^ L
  set v : ℝ := 2 ^ L
  have huv : u * v = 3 ^ L := by rw [← mul_pow]; norm_num
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have hX' : |X| ≤ 3 * 10 ^ 6 * u + v := by
    rw [← huv] at hX
    refine (sq_le_sq₀ (abs_nonneg X) (by positivity)).mp ?_
    rw [sq_abs]
    nlinarith [sq_nonneg (3 * 10 ^ 6 * u - v), mul_nonneg hu hv]
  have := abs_add_le X (ψ r)
  linarith

theorem log_tend : Tendsto (fun n : ℕ => Nat.log 4 n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨4 ^ b, fun n hn => Nat.le_log_of_pow_le (by norm_num) hn⟩

/-- The frequency of 0. -/
noncomputable def f0 : ℝ := Z / Lr

theorem Lr_pos : 0 < Lr := by unfold Lr; nlinarith [ρ_lo]

theorem N0_lim : Tendsto (fun p : ℕ => (N0 p : ℝ) / p) atTop (𝓝 f0) := by
  have hL := Lr_pos
  have hg : Tendsto (fun p : ℕ => 3 * 10 ^ 6 * (3 / 8 : ℝ) ^ Nat.log 4 p +
      (1 / 2 : ℝ) ^ Nat.log 4 p + 175 / (p : ℝ)) atTop (𝓝 0) := by
    have t1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 8)
      (by norm_num)).comp log_tend).const_mul (3 * 10 ^ 6)
    have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp log_tend
    have t3 := tendsto_const_div_atTop_nhds_zero_nat (175 : ℝ)
    simpa using (t1.add t2).add t3
  have hD : Tendsto (fun p : ℕ => (Lr * N0 p - Z * p) / p) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have h4 : (4 : ℝ) ^ Nat.log 4 p ≤ p := by exact_mod_cast Nat.pow_log_le_self 4 (by omega)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp', div_le_iff₀ hp']
    have e1 : (3 / 8 : ℝ) ^ Nat.log 4 p * 4 ^ Nat.log 4 p = (3 / 2) ^ Nat.log 4 p := by
      rw [← mul_pow]; norm_num
    have e2 : (1 / 2 : ℝ) ^ Nat.log 4 p * 4 ^ Nat.log 4 p = 2 ^ Nat.log 4 p := by
      rw [← mul_pow]; norm_num
    have h6 : (0 : ℝ) ≤ (3 / 8) ^ Nat.log 4 p := by positivity
    have h7 : (0 : ℝ) ≤ (1 / 2) ^ Nat.log 4 p := by positivity
    have e3 : 175 / (p : ℝ) * p = 175 := by field_simp
    calc |Lr * N0 p - Z * p| ≤ 3 * 10 ^ 6 * (3 / 2 : ℝ) ^ Nat.log 4 p + 2 ^ Nat.log 4 p + 175 :=
          disc p hp
      _ = 3 * 10 ^ 6 * ((3 / 8 : ℝ) ^ Nat.log 4 p * 4 ^ Nat.log 4 p) +
          (1 / 2 : ℝ) ^ Nat.log 4 p * 4 ^ Nat.log 4 p + 175 / (p : ℝ) * p := by
          rw [e1, e2, e3]
      _ ≤ 3 * 10 ^ 6 * ((3 / 8 : ℝ) ^ Nat.log 4 p * p) +
          (1 / 2 : ℝ) ^ Nat.log 4 p * p + 175 / (p : ℝ) * p := by gcongr
      _ = _ := by ring
  have := (hD.add_const Z).div_const Lr
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp' : (p : ℝ) ≠ 0 := by positivity
  field_simp
  ring

abbrev P0 (i : ℕ) : Prop := W i = 0

theorem p_inf : (Set.ofPred P0).Infinite := by
  intro hfin
  have hf : 0 < f0 := div_pos Z_pos Lr_pos
  have hC : ∀ n, N0 n ≤ hfin.toFinset.card := fun n => Nat.count_le_card hfin _
  have h0 : Tendsto (fun n : ℕ => (hfin.toFinset.card : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hle : f0 ≤ 0 := by
    refine le_of_tendsto_of_tendsto' N0_lim h0 fun n => ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hC n) (by positivity)
  linarith

theorem count_two (j : ℕ) : j ≤ N0 (2 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : N0 (2 * (j + 1)) = N0 (2 * j) + (if W (2 * j) = 0 then 1 else 0) +
        (if W (2 * j + 1) = 0 then 1 else 0) := by
      unfold N0; rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.count_succ, Nat.count_succ]
    rw [e]
    rcases W_adj (2 * j) with h | h <;> simp [h] <;> split_ifs <;> omega

theorem final : ∃ m : ℝ, (1.20 ≤ m ∧ m < 1.21) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  have hL := Lr_pos
  have hZ := Z_pos
  have hm1 : 1.20 ≤ Lr / Z := by
    rw [le_div_iff₀ hZ]; unfold Lr Z; nlinarith [ρ_lo, ρ_hi]
  have hm2 : Lr / Z < 1.21 := by
    rw [div_lt_iff₀ hZ]; unfold Lr Z; nlinarith [ρ_lo, ρ_hi]
  have hN : ∀ n, 1 ≤ n → N0 (a n) = n := by
    intro n hn
    unfold N0 a
    rw [Nat.count_succ, Nat.count_nth_of_infinite p_inf,
      if_pos (Nat.nth_mem_of_infinite p_inf _)]
    omega
  have hlo : ∀ n, 1 ≤ n → n ≤ a n := by
    intro n hn
    have : n - 1 ≤ Nat.nth (fun i => W i = 0) (n - 1) := Nat.le_nth fun hf => absurd hf p_inf
    unfold a; omega
  have hhi : ∀ n, 1 ≤ n → a n ≤ 2 * n := by
    intro n hn
    have := Nat.nth_lt_of_lt_count (p := fun i => W i = 0) (k := n - 1) (n := 2 * n)
      (by have := count_two n; unfold N0 at this; omega)
    unfold a; omega
  have hat : Tendsto a atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => ?_⟩
    have := hlo n (by omega); omega
  refine ⟨Lr / Z, ⟨hm1, hm2⟩, ?_, ?_⟩
  · have hlim := (N0_lim.comp hat).inv₀ (ne_of_gt (div_pos hZ hL))
    have hval : f0⁻¹ = Lr / Z := by unfold f0; rw [inv_div]
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp, hN n hn, inv_div]
  · intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ) ≤ a n := by exact_mod_cast hlo n hn
    have h2 : (a n : ℝ) ≤ 2 * n := by exact_mod_cast hhi n hn
    have h3 : 1 ≤ (a n : ℝ) / n := by rw [le_div_iff₀ hn']; linarith
    have h4 : (a n : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hn']; linarith
    constructor <;> linarith

end OMA.P_oeis_a287527

theorem OMA.solution : type_of% @OMA.S_oeis_a287527.main := OMA.P_oeis_a287527.final
