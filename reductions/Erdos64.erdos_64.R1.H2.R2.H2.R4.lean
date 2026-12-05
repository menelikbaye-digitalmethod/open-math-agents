import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2
import Mathlib

open SimpleGraph

namespace E64L

theorem fin_sub_one {N : ℕ} (hN : 2 ≤ N) (a b : Fin N) :
    (a - b).val = 1 ↔ (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = N)) := by
  rcases le_or_gt b a with h | h
  · have e := Fin.coe_sub_iff_le.2 h
    have h2 : b.val ≤ a.val := h
    omega
  · have e := Fin.coe_sub_iff_lt.2 h
    have h2 : a.val < b.val := h
    have := b.isLt
    omega

theorem copyOf {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n) (f : Fin n → V)
    (finj : Function.Injective f)
    (fadj : ∀ a b : Fin n, (b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = n)) →
      G.Adj (f b) (f a)) : cycleGraph n ⊑ G :=
  ⟨⟨⟨f, by
    intro a b hab
    rw [cycleGraph_adj'] at hab
    rcases hab with h | h
    · rw [fin_sub_one hn] at h
      exact (fadj a b h).symm
    · rw [fin_sub_one hn] at h
      exact fadj b a h⟩, finj⟩⟩

variable {V : Type*} {G : SimpleGraph V}

theorem Q_copy {n : ℕ} (hn : 3 ≤ n)
    (h : ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) :
    cycleGraph n ⊑ G := by
  obtain ⟨f, hi, ha, hc⟩ := h
  refine copyOf (by omega) (fun k : Fin n => f k.val) ?_ ?_
  · intro a b hab
    exact Fin.ext (hi _ _ a.isLt b.isLt hab)
  · intro a b hab
    show G.Adj (f b.val) (f a.val)
    have hb := b.isLt
    rcases hab with h1 | ⟨h1, h2⟩
    · rw [← h1]
      exact ha _ (by omega)
    · rw [h1, show b.val = n - 1 by omega]
      exact hc

theorem raw_per {n : ℕ} (hn : 3 ≤ n)
    (h : ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) :
    ∃ x : ℕ → V, (∀ k, x (k + n) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < n → b < n → x (s + a) = x (s + b) → a = b) := by
  obtain ⟨f, hi, ha, hc⟩ := h
  have hn0 : 0 < n := by omega
  refine ⟨fun k => f (k % n), fun k => ?_, fun k => ?_, fun s a b ha2 hb2 hab => ?_⟩
  · show f ((k + n) % n) = f (k % n)
    rw [Nat.add_mod_right]
  · show G.Adj (f (k % n)) (f ((k + 1) % n))
    have h2 := Nat.add_mod k 1 n
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at h2
    have h1 := Nat.mod_lt k hn0
    by_cases h : k % n + 1 < n
    · rw [h2, Nat.mod_eq_of_lt h]
      exact ha _ h
    · have e : k % n + 1 = n := by omega
      rw [h2, e, Nat.mod_self, show k % n = n - 1 by omega]
      exact hc
  · have e : (s + a) % n = (s + b) % n := hi _ _ (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0) hab
    have e2 : a % n = b % n := Nat.ModEq.add_left_cancel' s e
    rwa [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at e2

theorem per_mul {n : ℕ} {x : ℕ → V} (h : ∀ k, x (k + n) = x k) (m k : ℕ) :
    x (k + m * n) = x k := by
  induction m with
  | zero => simp
  | succ m ih => rw [show k + (m + 1) * n = k + m * n + n by ring, h, ih]

theorem chord {n : ℕ} {x : ℕ → V}
    (hx : (∀ k, x (k + n) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < n → b < n → x (s + a) = x (s + b) → a = b)) (s d : ℕ) (hdn : d < n)
    (h : G.Adj (x (s + d)) (x s)) :
    ∃ f : ℕ → V, (∀ a b, a < d + 1 → b < d + 1 → f a = f b → a = b) ∧
      (∀ k, k + 1 < d + 1 → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (d + 1 - 1)) (f 0) := by
  obtain ⟨hp, ha, hi⟩ := hx
  refine ⟨fun k => x (s + k), fun a b ha2 hb2 hab => hi s a b (by omega) (by omega) hab,
    fun k _ => ha (s + k), h⟩

theorem apex {n : ℕ} {x : ℕ → V}
    (hx : (∀ k, x (k + n) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < n → b < n → x (s + a) = x (s + b) → a = b)) (w : V) (s e : ℕ) (hen : e < n)
    (hw : ∀ k, w ≠ x k) (h1 : G.Adj w (x s)) (h2 : G.Adj (x (s + e)) w) :
    ∃ f : ℕ → V, (∀ a b, a < e + 2 → b < e + 2 → f a = f b → a = b) ∧
      (∀ k, k + 1 < e + 2 → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (e + 2 - 1)) (f 0) := by
  obtain ⟨hp, ha, hi⟩ := hx
  refine ⟨fun k => if k ≤ e then x (s + k) else w, fun a b ha2 hb2 hab => ?_, fun k hk => ?_, ?_⟩
  · have hab2 : (if a ≤ e then x (s + a) else w) = (if b ≤ e then x (s + b) else w) := hab
    by_cases h3 : a ≤ e <;> by_cases h4 : b ≤ e
    · rw [if_pos h3, if_pos h4] at hab2
      exact hi s a b (by omega) (by omega) hab2
    · rw [if_pos h3, if_neg h4] at hab2
      exact absurd hab2.symm (hw _)
    · rw [if_neg h3, if_pos h4] at hab2
      exact absurd hab2 (hw _)
    · omega
  · show G.Adj (if k ≤ e then x (s + k) else w) (if k + 1 ≤ e then x (s + (k + 1)) else w)
    have k0 : k ≤ e := by omega
    rw [if_pos k0]
    by_cases h3 : k + 1 ≤ e
    · rw [if_pos h3]
      exact ha (s + k)
    · rw [if_neg h3, show k = e by omega]
      exact h2
  · show G.Adj (if e + 2 - 1 ≤ e then x (s + (e + 2 - 1)) else w) (if 0 ≤ e then x (s + 0) else w)
    have k0 : ¬ e + 2 - 1 ≤ e := by omega
    rw [if_neg k0, if_pos (Nat.zero_le e)]
    exact h1

theorem detour {g : ℕ} {x y : ℕ → V}
    (hx : (∀ k, x (k + g) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < g → b < g → x (s + a) = x (s + b) → a = b))
    (hy1 : ∀ k, G.Adj (x k) (y k)) (hy2 : ∀ k, G.Adj (y k) (x (k + 1)))
    (hne : ∀ i j, y i ≠ x j) (hyi : ∀ i j, i < g → j < g → y i = y j → i = j)
    (s : ℕ) (hs : s ≤ g) (hg : 1 ≤ g) :
    ∃ f : ℕ → V, (∀ a b, a < g + s → b < g + s → f a = f b → a = b) ∧
      (∀ k, k + 1 < g + s → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (g + s - 1)) (f 0) := by
  obtain ⟨hp, ha, hi⟩ := hx
  have hi0 : ∀ a b, a < g → b < g → x a = x b → a = b := fun a b h1 h2 h =>
    hi 0 a b h1 h2 (by rw [Nat.zero_add, Nat.zero_add]; exact h)
  refine ⟨fun k => if k < 2 * s then (if k % 2 = 0 then x (k / 2) else y (k / 2)) else x (k - s),
    ?_, ?_, ?_⟩
  · intro a b ha2 hb2 hab0
    have hab : (if a < 2 * s then (if a % 2 = 0 then x (a / 2) else y (a / 2)) else x (a - s)) =
      (if b < 2 * s then (if b % 2 = 0 then x (b / 2) else y (b / 2)) else x (b - s)) := hab0
    by_cases a1 : a < 2 * s <;> by_cases b1 : b < 2 * s
    · rw [if_pos a1, if_pos b1] at hab
      by_cases a2 : a % 2 = 0 <;> by_cases b2 : b % 2 = 0
      · rw [if_pos a2, if_pos b2] at hab
        have := hi0 _ _ (by omega) (by omega) hab
        omega
      · rw [if_pos a2, if_neg b2] at hab
        exact absurd hab.symm (hne _ _)
      · rw [if_neg a2, if_pos b2] at hab
        exact absurd hab (hne _ _)
      · rw [if_neg a2, if_neg b2] at hab
        have := hyi _ _ (by omega) (by omega) hab
        omega
    · rw [if_pos a1, if_neg b1] at hab
      by_cases a2 : a % 2 = 0
      · rw [if_pos a2] at hab
        have := hi0 _ _ (by omega) (by omega) hab
        omega
      · rw [if_neg a2] at hab
        exact absurd hab (hne _ _)
    · rw [if_neg a1, if_pos b1] at hab
      by_cases b2 : b % 2 = 0
      · rw [if_pos b2] at hab
        have := hi0 _ _ (by omega) (by omega) hab
        omega
      · rw [if_neg b2] at hab
        exact absurd hab.symm (hne _ _)
    · rw [if_neg a1, if_neg b1] at hab
      have := hi0 _ _ (by omega) (by omega) hab
      omega
  · intro k hk
    show G.Adj (if k < 2 * s then (if k % 2 = 0 then x (k / 2) else y (k / 2)) else x (k - s))
      (if k + 1 < 2 * s then (if (k + 1) % 2 = 0 then x ((k + 1) / 2) else y ((k + 1) / 2))
        else x (k + 1 - s))
    by_cases k1 : k + 1 < 2 * s
    · have k0 : k < 2 * s := by omega
      rw [if_pos k0, if_pos k1]
      by_cases k2 : k % 2 = 0
      · have k3 : ¬ (k + 1) % 2 = 0 := by omega
        rw [if_pos k2, if_neg k3, show (k + 1) / 2 = k / 2 by omega]
        exact hy1 _
      · have k3 : (k + 1) % 2 = 0 := by omega
        rw [if_neg k2, if_pos k3, show (k + 1) / 2 = k / 2 + 1 by omega]
        exact hy2 _
    · rw [if_neg k1]
      by_cases k0 : k < 2 * s
      · have k2 : ¬ k % 2 = 0 := by omega
        rw [if_pos k0, if_neg k2, show k + 1 - s = k / 2 + 1 by omega]
        exact hy2 _
      · rw [if_neg k0, show k + 1 - s = k - s + 1 by omega]
        exact ha _
  · show G.Adj (if g + s - 1 < 2 * s then (if (g + s - 1) % 2 = 0 then x ((g + s - 1) / 2)
        else y ((g + s - 1) / 2)) else x (g + s - 1 - s))
      (if 0 < 2 * s then (if 0 % 2 = 0 then x (0 / 2) else y (0 / 2)) else x (0 - s))
    have e0 : (if 0 < 2 * s then (if 0 % 2 = 0 then x (0 / 2) else y (0 / 2)) else x (0 - s))
        = x 0 := by
      by_cases z : 0 < 2 * s
      · rw [if_pos z, if_pos (Nat.zero_mod 2)]
      · rw [if_neg z, Nat.zero_sub]
    rw [e0]
    by_cases k1 : g + s - 1 < 2 * s
    · have k2 : ¬ (g + s - 1) % 2 = 0 := by omega
      rw [if_pos k1, if_neg k2, show (g + s - 1) / 2 = g - 1 by omega]
      have t := hy2 (g - 1)
      rw [show g - 1 + 1 = 0 + g by omega, hp] at t
      exact t
    · rw [if_neg k1, show g + s - 1 - s = g - 1 by omega]
      have t := ha (g - 1)
      rw [show g - 1 + 1 = 0 + g by omega, hp] at t
      exact t

theorem weave {g : ℕ} {x y : ℕ → V} (T : Finset ℕ)
    (hx : (∀ k, x (k + g) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < g → b < g → x (s + a) = x (s + b) → a = b))
    (hT : ∀ i ∈ T, i < g)
    (hy1 : ∀ k ∈ T, G.Adj (x k) (y k)) (hy2 : ∀ k ∈ T, G.Adj (y k) (x (k + 1)))
    (hne : ∀ i ∈ T, ∀ j, y i ≠ x j) (hyi : ∀ i ∈ T, ∀ j ∈ T, y i = y j → i = j) (hg : 1 ≤ g) :
    ∃ f : ℕ → V, (∀ a b, a < g + T.card → b < g + T.card → f a = f b → a = b) ∧
      (∀ k, k + 1 < g + T.card → G.Adj (f k) (f (k + 1))) ∧
      G.Adj (f (g + T.card - 1)) (f 0) := by
  classical
  obtain ⟨hp, ha, hi⟩ := hx
  have hi0 : ∀ a b, a < g → b < g → x a = x b → a = b := fun a b h1 h2 h =>
    hi 0 a b h1 h2 (by rw [Nat.zero_add, Nat.zero_add]; exact h)
  obtain ⟨c, hc0, hcs, hcm, hcg⟩ : ∃ c : ℕ → ℕ, c 0 = 0 ∧
      (∀ k, c (k + 1) = c k + if k ∈ T then 1 else 0) ∧ (∀ a b, a ≤ b → c a ≤ c b) ∧
      c g = T.card := by
    refine ⟨Nat.count (fun i => i ∈ T), Nat.count_zero _, fun k => Nat.count_succ _ _,
      fun a b h => Nat.count_monotone _ h, ?_⟩
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hT i h, h⟩⟩
  obtain ⟨q, q0, qs⟩ : ∃ q : ℕ → ℕ, q 0 = 0 ∧
      ∀ n, q (n + 1) = if q n % 2 = 0 ∧ q n / 2 ∉ T then q n + 2 else q n + 1 :=
    ⟨fun n => Nat.rec 0 (fun _ r => if r % 2 = 0 ∧ r / 2 ∉ T then r + 2 else r + 1) n,
      rfl, fun n => rfl⟩
  have inv : ∀ n, (q n % 2 = 1 → q n / 2 ∈ T) ∧ n = q n / 2 + c (q n / 2) + q n % 2 := by
    intro n
    induction n with
    | zero =>
      rw [q0]
      exact ⟨fun h => by omega, by simp [hc0]⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      by_cases hA : q n % 2 = 0 ∧ q n / 2 ∉ T
      · have h0 := hA.1
        rw [qs n, if_pos hA, show (q n + 2) / 2 = q n / 2 + 1 by omega, hcs, if_neg hA.2]
        exact ⟨fun h => by omega, by omega⟩
      · rw [qs n, if_neg hA]
        by_cases hpar : q n % 2 = 0
        · have hT2 : q n / 2 ∈ T := by
            by_contra h
            exact hA ⟨hpar, h⟩
          rw [show (q n + 1) / 2 = q n / 2 by omega]
          exact ⟨fun _ => hT2, by omega⟩
        · have hT2 := i1 (by omega)
          rw [show (q n + 1) / 2 = q n / 2 + 1 by omega, hcs, if_pos hT2]
          exact ⟨fun h => by omega, by omega⟩
  have hlt : ∀ n, n < g + T.card → q n / 2 < g := by
    intro n hn
    by_contra h
    have h1 := hcm g (q n / 2) (by omega)
    have h2 := (inv n).2
    omega
  have hTc : ∀ k, k ∈ T → c k + 1 ≤ T.card := by
    intro k hk
    have h1 := hcm (k + 1) g (hT k hk)
    rw [hcs, if_pos hk] at h1
    omega
  have hadj : ∀ k, G.Adj (if q k % 2 = 0 then x (q k / 2) else y (q k / 2))
      (if q (k + 1) % 2 = 0 then x (q (k + 1) / 2) else y (q (k + 1) / 2)) := by
    intro k
    obtain ⟨i1, _⟩ := inv k
    by_cases hA : q k % 2 = 0 ∧ q k / 2 ∉ T
    · have h0 := hA.1
      have e : q (k + 1) = q k + 2 := by rw [qs k, if_pos hA]
      rw [e, if_pos h0, if_pos (show (q k + 2) % 2 = 0 by omega),
        show (q k + 2) / 2 = q k / 2 + 1 by omega]
      exact ha _
    · have e : q (k + 1) = q k + 1 := by rw [qs k, if_neg hA]
      rw [e]
      by_cases hpar : q k % 2 = 0
      · have hT2 : q k / 2 ∈ T := by
          by_contra h
          exact hA ⟨hpar, h⟩
        rw [if_pos hpar, if_neg (show ¬ (q k + 1) % 2 = 0 by omega),
          show (q k + 1) / 2 = q k / 2 by omega]
        exact hy1 _ hT2
      · rw [if_neg hpar, if_pos (show (q k + 1) % 2 = 0 by omega),
          show (q k + 1) / 2 = q k / 2 + 1 by omega]
        exact hy2 _ (i1 (by omega))
  have hend : q (g + T.card) = 2 * g := by
    obtain ⟨e1, e2⟩ := inv (g + T.card)
    have h1 : ¬ q (g + T.card) / 2 < g := by
      intro h
      have h3 := hcm (q (g + T.card) / 2) g (by omega)
      by_cases hpar : q (g + T.card) % 2 = 1
      · have := hTc _ (e1 hpar)
        omega
      · omega
    have h2 : ¬ g < q (g + T.card) / 2 := by
      intro h
      have h3 := hcm g (q (g + T.card) / 2) (by omega)
      omega
    have h4 : q (g + T.card) / 2 = g := by omega
    rw [h4, hcg] at e2
    omega
  refine ⟨fun n => if q n % 2 = 0 then x (q n / 2) else y (q n / 2), ?_, fun k _ => hadj k, ?_⟩
  · intro a b ha2 hb2 hab0
    have hab : (if q a % 2 = 0 then x (q a / 2) else y (q a / 2)) =
      (if q b % 2 = 0 then x (q b / 2) else y (q b / 2)) := hab0
    obtain ⟨a1, a3⟩ := inv a
    obtain ⟨b1, b3⟩ := inv b
    have la := hlt a ha2
    have lb := hlt b hb2
    by_cases a2 : q a % 2 = 0 <;> by_cases b2 : q b % 2 = 0
    · rw [if_pos a2, if_pos b2] at hab
      have e := hi0 _ _ la lb hab
      rw [e] at a3
      omega
    · rw [if_pos a2, if_neg b2] at hab
      exact absurd hab.symm (hne _ (b1 (by omega)) _)
    · rw [if_neg a2, if_pos b2] at hab
      exact absurd hab (hne _ (a1 (by omega)) _)
    · rw [if_neg a2, if_neg b2] at hab
      have e := hyi _ (a1 (by omega)) _ (b1 (by omega)) hab
      rw [e] at a3
      omega
  · show G.Adj (if q (g + T.card - 1) % 2 = 0 then x (q (g + T.card - 1) / 2)
        else y (q (g + T.card - 1) / 2)) (if q 0 % 2 = 0 then x (q 0 / 2) else y (q 0 / 2))
    have t := hadj (g + T.card - 1)
    rw [show g + T.card - 1 + 1 = g + T.card by omega, hend,
      if_pos (show 2 * g % 2 = 0 by omega), show 2 * g / 2 = g by omega] at t
    have xg := hp 0
    rw [Nat.zero_add] at xg
    rw [q0, if_pos (Nat.zero_mod 2), Nat.zero_div, ← xg]
    exact t

theorem pow_window (g : ℕ) (hg : 5 ≤ g) : ∃ k, 2 ≤ k ∧ g ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * g := by
  have h3 : g < 2 ^ (Nat.log 2 g + 1) := Nat.lt_pow_succ_log_self (by norm_num) g
  refine ⟨Nat.log 2 g + 1, ?_, h3.le, ?_⟩
  · by_contra h
    have h1 : Nat.log 2 g + 1 ≤ 1 := by omega
    have h2 : 2 ^ (Nat.log 2 g + 1) ≤ 2 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) h1) (by norm_num)
    omega
  · rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show g ≠ 0 by omega)
    omega

theorem exists_cycle [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (hdeg : ∀ v, 3 ≤ G.degree v) : ∃ n, 4 ≤ n ∧ ∃ f : ℕ → V,
      (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0) := by
  classical
  have hb : ∀ m (f : ℕ → V), ((∀ a b, a ≤ m → b ≤ m → f a = f b → a = b) ∧
      ∀ k, k < m → G.Adj (f k) (f (k + 1))) → m < Fintype.card V := by
    intro m f hf
    have := Fintype.card_le_of_injective (fun k : Fin (m + 1) => f k.val)
      (fun a b hab => Fin.ext (hf.1 _ _ (by have := a.isLt; omega) (by have := b.isLt; omega) hab))
    rw [Fintype.card_fin] at this
    omega
  have hex : ∃ t, ∃ m, ∃ f : ℕ → V, ((∀ a b, a ≤ m → b ≤ m → f a = f b → a = b) ∧
      ∀ k, k < m → G.Adj (f k) (f (k + 1))) ∧ m + t = Fintype.card V := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨Fintype.card V, 0, fun _ => v,
      ⟨fun a b ha hb _ => by omega, fun k hk => by omega⟩, by omega⟩
  obtain ⟨m, f, hf, hm⟩ := Nat.find_spec hex
  have hmax : ∀ m2 (f2 : ℕ → V), ((∀ a b, a ≤ m2 → b ≤ m2 → f2 a = f2 b → a = b) ∧
      ∀ k, k < m2 → G.Adj (f2 k) (f2 (k + 1))) → m2 ≤ m := by
    intro m2 f2 hf2
    have h1 := hb m2 f2 hf2
    have h2 := Nat.find_min' hex
      ⟨m2, f2, hf2, show m2 + (Fintype.card V - m2) = Fintype.card V by omega⟩
    omega
  have hnb : ∀ w, G.Adj (f 0) w → ∃ j, j ≤ m ∧ f j = w := by
    intro w hw
    by_contra hcon
    push_neg at hcon
    have hP : (∀ a b, a ≤ m + 1 → b ≤ m + 1 →
        (fun k => if k = 0 then w else f (k - 1)) a =
          (fun k => if k = 0 then w else f (k - 1)) b → a = b) ∧
        ∀ k, k < m + 1 → G.Adj ((fun k => if k = 0 then w else f (k - 1)) k)
          ((fun k => if k = 0 then w else f (k - 1)) (k + 1)) := by
      refine ⟨fun a b ha hb hab0 => ?_, fun k hk => ?_⟩
      · have hab : (if a = 0 then w else f (a - 1)) = (if b = 0 then w else f (b - 1)) := hab0
        by_cases a0 : a = 0 <;> by_cases b0 : b = 0
        · omega
        · rw [if_pos a0, if_neg b0] at hab
          exact absurd hab.symm (hcon _ (by omega))
        · rw [if_neg a0, if_pos b0] at hab
          exact absurd hab (hcon _ (by omega))
        · rw [if_neg a0, if_neg b0] at hab
          have := hf.1 _ _ (by omega) (by omega) hab
          omega
      · show G.Adj (if k = 0 then w else f (k - 1)) (if k + 1 = 0 then w else f (k + 1 - 1))
        have k1 : ¬ k + 1 = 0 := by omega
        rw [if_neg k1]
        by_cases k0 : k = 0
        · rw [if_pos k0, k0]
          exact hw.symm
        · rw [if_neg k0]
          have t := hf.2 (k - 1) (by omega)
          rw [show k - 1 + 1 = k + 1 - 1 by omega] at t
          exact t
    have := hmax _ _ hP
    omega
  have hj : ∃ j, 3 ≤ j ∧ j ≤ m ∧ G.Adj (f 0) (f j) := by
    by_contra hcon
    push_neg at hcon
    have hsub : G.neighborFinset (f 0) ⊆ insert (f 1) (singleton (f 2)) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨j, hjm, rfl⟩ := hnb w hw
      have h3 : j < 3 := by
        by_contra h
        exact hcon j (by omega) hjm hw
      have h0 : j ≠ 0 := by
        rintro rfl
        exact (G.ne_of_adj hw) rfl
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h1 := Finset.card_le_card hsub
    have h2 : (insert (f 1) (singleton (f 2)) : Finset V).card ≤ 2 := Finset.card_le_two
    have h3 := hdeg (f 0)
    rw [← card_neighborFinset_eq_degree] at h3
    omega
  obtain ⟨j, hj3, hjm, hadj⟩ := hj
  exact ⟨j + 1, by omega, f, fun a b ha hb hab => hf.1 a b (by omega) (by omega) hab,
    fun k hk => hf.2 k (by omega), hadj.symm⟩

theorem main_tri_core
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (htri : ∀ u v, G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v)
    (hex : ∃ n, 4 ≤ n ∧ ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  classical
  obtain ⟨g, ⟨hg4, hQ⟩, hmin⟩ : ∃ g, (4 ≤ g ∧ ∃ f : ℕ → V,
      (∀ a b, a < g → b < g → f a = f b → a = b) ∧
      (∀ k, k + 1 < g → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (g - 1)) (f 0)) ∧
      ∀ n, 4 ≤ n → (∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
        (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) → g ≤ n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
  have hg5 : 5 ≤ g := by
    by_contra h
    have e : g = 4 := by omega
    subst e
    obtain ⟨f, hi, ha, hc⟩ := hQ
    rcases hc4 (f 0) (f 1) (f 2) (f 3) (ha 0 (by omega)) (ha 1 (by omega)) (ha 2 (by omega)) hc
      with h | h
    · have := hi 0 2 (by omega) (by omega) h
      omega
    · have := hi 1 3 (by omega) (by omega) h
      omega
  obtain ⟨x, hx⟩ := raw_per (by omega) hQ
  have hp := hx.1
  have ha := hx.2.1
  have hi := hx.2.2
  have nochord : ∀ s d, 2 ≤ d → d + 2 ≤ g → ¬ G.Adj (x (s + d)) (x s) := by
    intro s d h2 hd h
    have q1 := chord hx s d (by omega) h
    have q2 := chord hx (s + d) (g - d) (by omega) (by
      rw [show s + d + (g - d) = s + g by omega, hp]
      exact h.symm)
    by_cases h3 : 4 ≤ d + 1
    · have := hmin _ h3 q1
      omega
    · have := hmin (g - d + 1) (by omega) q2
      omega
  choose y hy1 hy2 using fun k => htri (x k) (x (k + 1)) (ha k)
  have hya : ∀ i t, y i ≠ x (i + t) := by
    intro i t h
    have e : x (i + t) = x (i + t % g) :=
      calc x (i + t) = x (i + t % g + t / g * g) := by
            rw [Nat.add_assoc, Nat.mul_comm, Nat.mod_add_div]
        _ = x (i + t % g) := per_mul hp _ _
    rw [e] at h
    have hr := Nat.mod_lt t (show 0 < g by omega)
    generalize t % g = r at h hr
    have a1 := hy1 i
    have a2 := hy2 i
    rw [h] at a1 a2
    by_cases r0 : r = 0
    · subst r0
      exact (G.ne_of_adj a1) rfl
    by_cases r1 : r = 1
    · subst r1
      exact (G.ne_of_adj a2) rfl
    by_cases r2 : r + 2 ≤ g
    · exact nochord i r (by omega) r2 a1.symm
    · refine nochord (i + 1) (g - 2) (by omega) (by omega) ?_
      rw [show i + 1 + (g - 2) = i + r by omega]
      exact a2
  have hne : ∀ i j, y i ≠ x j := by
    intro i j
    by_cases h : i ≤ j
    · have := hya i (j - i)
      rwa [show i + (j - i) = j by omega] at this
    · have hig : i ≤ i * g := Nat.le_mul_of_pos_right i (by omega)
      have := hya i (j + i * g - i)
      rw [show i + (j + i * g - i) = j + i * g by omega, per_mul hp] at this
      exact this
  have apexfar : ∀ w s e, (∀ k, w ≠ x k) → 2 ≤ e → e + 2 ≤ g → G.Adj w (x s) →
      G.Adj (x (s + e)) w → False := by
    intro w s e hw h2 he a1 a2
    have c4 : ∀ t, G.Adj w (x t) → G.Adj (x (t + 2)) w → False := by
      intro t b1 b2
      rcases hc4 (x t) (x (t + 1)) (x (t + 2)) w (ha t) (ha (t + 1)) b2 b1 with h | h
      · have := hi t 0 2 (by omega) (by omega) h
        omega
      · exact hw _ h.symm
    by_cases e2 : e = 2
    · subst e2
      exact c4 s a1 a2
    by_cases e3 : e + 3 ≤ g
    · have q := apex hx w s e (by omega) hw a1 a2
      have := hmin _ (by omega) q
      omega
    · refine c4 (s + e) a2.symm ?_
      rw [show s + e + 2 = s + g by omega, hp]
      exact a1.symm
  have key : ∀ i j, i < j → j < g → y i ≠ y j := by
    intro i j hij hj h
    have b1 := hy1 j
    have b2 := hy2 j
    rw [← h] at b1 b2
    by_cases d1 : j = i + 1
    · subst d1
      exact apexfar (y i) i 2 (hne i) (by omega) (by omega) (hy1 i).symm b2.symm
    by_cases d2 : j + 2 ≤ i + g
    · refine apexfar (y i) i (j - i) (hne i) (by omega) (by omega) (hy1 i).symm ?_
      rw [show i + (j - i) = j by omega]
      exact b1
    · refine apexfar (y i) j 2 (hne i) (by omega) (by omega) b1.symm ?_
      rw [show j + 2 = i + 1 + g by omega, hp]
      exact (hy2 i).symm
  have hyi : ∀ i j, i < g → j < g → y i = y j → i = j := by
    intro i j hi2 hj2 h
    by_contra hn
    rcases Nat.lt_or_gt_of_ne hn with h1 | h1
    · exact key i j h1 hj2 h
    · exact key j i h1 hi2 h.symm
  obtain ⟨k, hk2, hk1, hk3⟩ := pow_window g hg5
  have q := detour hx hy1 hy2 hne hyi (2 ^ k - g) (by omega) (by omega)
  rw [show g + (2 ^ k - g) = 2 ^ k by omega] at q
  exact ⟨k, hk2, Q_copy (by omega) q⟩

theorem shortest_window_core
    (hex : ∃ n, 4 ≤ n ∧ ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0))
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) :
    ∃ g, 5 ≤ g ∧ ∃ x : ℕ → V, ((∀ k, x (k + g) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < g → b < g → x (s + a) = x (s + b) → a = b)) ∧
      (∀ n, 4 ≤ n → (∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
        (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) → g ≤ n) ∧
      ∀ T : Finset ℕ, (∀ i ∈ T, i < g) →
        (∀ i ∈ T, ∃ w, G.Adj (x i) w ∧ G.Adj w (x (i + 1))) →
        ∃ f : ℕ → V, (∀ a b, a < g + T.card → b < g + T.card → f a = f b → a = b) ∧
          (∀ k, k + 1 < g + T.card → G.Adj (f k) (f (k + 1))) ∧
          G.Adj (f (g + T.card - 1)) (f 0) := by
  classical
  have hex2 := hex
  obtain ⟨g, ⟨hg4, hQ⟩, hmin⟩ : ∃ g, (4 ≤ g ∧ ∃ f : ℕ → V,
      (∀ a b, a < g → b < g → f a = f b → a = b) ∧
      (∀ k, k + 1 < g → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (g - 1)) (f 0)) ∧
      ∀ n, 4 ≤ n → (∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
        (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) → g ≤ n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
  have hg5 : 5 ≤ g := by
    by_contra h
    have e : g = 4 := by omega
    subst e
    obtain ⟨f, hi, ha, hc⟩ := hQ
    rcases hc4 (f 0) (f 1) (f 2) (f 3) (ha 0 (by omega)) (ha 1 (by omega)) (ha 2 (by omega)) hc
      with h | h
    · have := hi 0 2 (by omega) (by omega) h
      omega
    · have := hi 1 3 (by omega) (by omega) h
      omega
  obtain ⟨x, hx⟩ := raw_per (by omega) hQ
  have hp := hx.1
  have ha := hx.2.1
  have hi := hx.2.2
  have nochord : ∀ s d, 2 ≤ d → d + 2 ≤ g → ¬ G.Adj (x (s + d)) (x s) := by
    intro s d h2 hd h
    have q1 := chord hx s d (by omega) h
    have q2 := chord hx (s + d) (g - d) (by omega) (by
      rw [show s + d + (g - d) = s + g by omega, hp]
      exact h.symm)
    by_cases h3 : 4 ≤ d + 1
    · have := hmin _ h3 q1
      omega
    · have := hmin (g - d + 1) (by omega) q2
      omega
  refine ⟨g, hg5, x, hx, hmin, ?_⟩
  intro T hT htri
  have hsel : ∀ k, ∃ w, k ∈ T → G.Adj (x k) w ∧ G.Adj w (x (k + 1)) := by
    intro k
    by_cases h : k ∈ T
    · obtain ⟨w, hw⟩ := htri k h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨x 0, fun h2 => absurd h2 h⟩
  choose y hy using hsel
  have hy1 : ∀ k ∈ T, G.Adj (x k) (y k) := fun k hk => (hy k hk).1
  have hy2 : ∀ k ∈ T, G.Adj (y k) (x (k + 1)) := fun k hk => (hy k hk).2
  have hya : ∀ i ∈ T, ∀ t, y i ≠ x (i + t) := by
    intro i hiT t h
    have e : x (i + t) = x (i + t % g) :=
      calc x (i + t) = x (i + t % g + t / g * g) := by
            rw [Nat.add_assoc, Nat.mul_comm, Nat.mod_add_div]
        _ = x (i + t % g) := per_mul hp _ _
    rw [e] at h
    have hr := Nat.mod_lt t (show 0 < g by omega)
    generalize t % g = r at h hr
    have a1 := hy1 i hiT
    have a2 := hy2 i hiT
    rw [h] at a1 a2
    by_cases r0 : r = 0
    · subst r0
      exact (G.ne_of_adj a1) rfl
    by_cases r1 : r = 1
    · subst r1
      exact (G.ne_of_adj a2) rfl
    by_cases r2 : r + 2 ≤ g
    · exact nochord i r (by omega) r2 a1.symm
    · refine nochord (i + 1) (g - 2) (by omega) (by omega) ?_
      rw [show i + 1 + (g - 2) = i + r by omega]
      exact a2
  have hne : ∀ i ∈ T, ∀ j, y i ≠ x j := by
    intro i hiT j
    by_cases h : i ≤ j
    · have := hya i hiT (j - i)
      rwa [show i + (j - i) = j by omega] at this
    · have hig : i ≤ i * g := Nat.le_mul_of_pos_right i (by omega)
      have := hya i hiT (j + i * g - i)
      rw [show i + (j + i * g - i) = j + i * g by omega, per_mul hp] at this
      exact this
  have apexfar : ∀ w s e, (∀ k, w ≠ x k) → 2 ≤ e → e + 2 ≤ g → G.Adj w (x s) →
      G.Adj (x (s + e)) w → False := by
    intro w s e hw h2 he a1 a2
    have c4 : ∀ t, G.Adj w (x t) → G.Adj (x (t + 2)) w → False := by
      intro t b1 b2
      rcases hc4 (x t) (x (t + 1)) (x (t + 2)) w (ha t) (ha (t + 1)) b2 b1 with h | h
      · have := hi t 0 2 (by omega) (by omega) h
        omega
      · exact hw _ h.symm
    by_cases e2 : e = 2
    · subst e2
      exact c4 s a1 a2
    by_cases e3 : e + 3 ≤ g
    · have q := apex hx w s e (by omega) hw a1 a2
      have := hmin _ (by omega) q
      omega
    · refine c4 (s + e) a2.symm ?_
      rw [show s + e + 2 = s + g by omega, hp]
      exact a1.symm
  have key : ∀ i ∈ T, ∀ j ∈ T, i < j → j < g → y i ≠ y j := by
    intro i hiT j hjT hij hj h
    have b1 := hy1 j hjT
    have b2 := hy2 j hjT
    rw [← h] at b1 b2
    by_cases d1 : j = i + 1
    · subst d1
      exact apexfar (y i) i 2 (hne i hiT) (by omega) (by omega) (hy1 i hiT).symm b2.symm
    by_cases d2 : j + 2 ≤ i + g
    · refine apexfar (y i) i (j - i) (hne i hiT) (by omega) (by omega) (hy1 i hiT).symm ?_
      rw [show i + (j - i) = j by omega]
      exact b1
    · refine apexfar (y i) j 2 (hne i hiT) (by omega) (by omega) b1.symm ?_
      rw [show j + 2 = i + 1 + g by omega, hp]
      exact (hy2 i hiT).symm
  have hyi : ∀ i ∈ T, ∀ j ∈ T, y i = y j → i = j := by
    intro i hiT j hjT h
    by_contra hn
    rcases Nat.lt_or_gt_of_ne hn with h1 | h1
    · exact key i hiT j hjT h1 (hT j hjT) h
    · exact key j hjT i hiT h1 (hT i hiT) h.symm
  exact weave T hx hT hy1 hy2 hne hyi (by omega)

theorem few_triangles [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno : ∀ k, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G) :
    ∃ g, 5 ≤ g ∧ ∃ x : ℕ → V, ((∀ k, x (k + g) = x k) ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
      (∀ s a b, a < g → b < g → x (s + a) = x (s + b) → a = b)) ∧
      (∀ n, 4 ≤ n → (∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
        (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) → g ≤ n) ∧
      ∀ T : Finset ℕ, (∀ i ∈ T, i < g) →
        (∀ i ∈ T, ∃ w, G.Adj (x i) w ∧ G.Adj w (x (i + 1))) →
        ∀ k, g ≤ 2 ^ k → g + T.card < 2 ^ k := by
  obtain ⟨g, hg5, x, hx, hmin, hw⟩ := shortest_window_core (exists_cycle hdeg) hc4
  refine ⟨g, hg5, x, hx, hmin, ?_⟩
  intro T hT htri k hk
  by_contra hcon
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show 2 ^ k - g ≤ T.card by omega)
  have q := hw S (fun i hi => hT i (hS hi)) (fun i hi => htri i (hS hi))
  rw [hcard, show g + (2 ^ k - g) = 2 ^ k by omega] at q
  have hk2 : 2 ≤ k := by
    by_contra h
    have h2 : 2 ^ k ≤ 2 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (show k ≤ 1 by omega)) (by norm_num)
    omega
  exact hno k hk2 (Q_copy (by omega) q)

theorem copy_Q {n : ℕ} (hn : 3 ≤ n) (h : cycleGraph n ⊑ G) :
    ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0) := by
  obtain ⟨c⟩ := h
  have hn0 : 0 < n := by omega
  refine ⟨fun k => c ⟨k % n, Nat.mod_lt k hn0⟩, fun a b ha hb hab => ?_, fun k hk => ?_, ?_⟩
  · have e : a % n = b % n := congrArg Fin.val (c.injective hab)
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  · refine c.toHom.map_adj ?_
    rw [cycleGraph_adj']
    right
    rw [fin_sub_one (by omega)]
    left
    show k % n + 1 = (k + 1) % n
    rw [Nat.mod_eq_of_lt (show k < n by omega), Nat.mod_eq_of_lt hk]
  · refine c.toHom.map_adj ?_
    rw [cycleGraph_adj']
    right
    rw [fin_sub_one (by omega)]
    right
    show 0 % n = 0 ∧ (n - 1) % n + 1 = n
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
    exact ⟨rfl, by omega⟩

theorem main_tri [Fintype V] [DecidableRel G.Adj] [Nonempty V] (hdeg : ∀ v, 3 ≤ G.degree v)
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (htri : ∀ u v, G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G :=
  main_tri_core hc4 htri (exists_cycle hdeg)

theorem tri_closure
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {n : ℕ} (hn : 5 ≤ n) {x : ℕ → V} (hp : ∀ k, x (k + n) = x k)
    (ha : ∀ k, G.Adj (x k) (x (k + 1)))
    (hi : ∀ a b, a < n → b < n → x a = x b → a = b)
    (ht : ∀ k, ∃ w, G.Adj (x k) w ∧ G.Adj w (x (k + 1))) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨G2, hG2⟩ : ∃ G2 : SimpleGraph V, ∀ u v, G2.Adj u v ↔
      (G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v) := by
    refine ⟨SimpleGraph.fromRel (fun u v => G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v),
      fun u v => ?_⟩
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · obtain ⟨h1, w, h2, h3⟩ := h
        exact ⟨h1.symm, w, h3.symm, h2.symm⟩
    · intro h
      exact ⟨G.ne_of_adj h.1, Or.inl h⟩
  have hle : G2 ≤ G := fun u v h => ((hG2 u v).1 h).1
  have h2 : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G2 := by
    refine main_tri_core ?_ ?_ ⟨n, by omega, x, hi, fun k _ => (hG2 _ _).2 ⟨ha k, ht k⟩, ?_⟩
    · intro a p b q h1 h2 h3 h4
      exact hc4 a p b q ((hG2 _ _).1 h1).1 ((hG2 _ _).1 h2).1 ((hG2 _ _).1 h3).1
        ((hG2 _ _).1 h4).1
    · intro u v h
      obtain ⟨huv, w, huw, hwv⟩ := (hG2 u v).1 h
      exact ⟨w, (hG2 _ _).2 ⟨huw, v, huv, hwv.symm⟩, (hG2 _ _).2 ⟨hwv, u, huw.symm, huv⟩⟩
    · have t := ha (n - 1)
      have t2 := ht (n - 1)
      rw [show n - 1 + 1 = 0 + n by omega, hp] at t t2
      exact (hG2 _ _).2 ⟨t, t2⟩
  obtain ⟨k, hk, hc⟩ := h2
  exact ⟨k, hk, hc.trans (IsContained.of_le hle)⟩

theorem pow_window2 (g : ℕ) (hg : 5 ≤ g) : ∃ k, 2 ≤ k ∧ g ≤ 2 ^ k ∧ 2 ^ k + 2 ≤ 2 * g := by
  by_cases h5 : g = 5
  · exact ⟨3, by omega, by subst h5; norm_num, by subst h5; norm_num⟩
  · obtain ⟨k, hk2, hk1, hk3⟩ := pow_window (g - 1) (by omega)
    by_cases h : g ≤ 2 ^ k
    · exact ⟨k, hk2, h, by omega⟩
    · refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · rw [pow_succ]
        omega

theorem free2_core
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (p1 q1 p2 q2 : V)
    (htri : ∀ u v, G.Adj u v → (∃ w, G.Adj u w ∧ G.Adj w v) ∨ (u = p1 ∧ v = q1) ∨
      (u = q1 ∧ v = p1) ∨ (u = p2 ∧ v = q2) ∨ (u = q2 ∧ v = p2))
    (hex : ∃ n, 4 ≤ n ∧ ∃ f : ℕ → V, (∀ a b, a < n → b < n → f a = f b → a = b) ∧
      (∀ k, k + 1 < n → G.Adj (f k) (f (k + 1))) ∧ G.Adj (f (n - 1)) (f 0)) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨g, hg5, x, ⟨hp, ha, hi⟩, -, hw⟩ := shortest_window_core hex hc4
  have hmod : ∀ a b, a < g → b ≤ g → x a = x b → a = b ∨ (a = 0 ∧ b = g) := by
    intro a b h1 h2 h
    by_cases hb : b < g
    · left
      exact hi 0 a b h1 hb (by rw [Nat.zero_add, Nat.zero_add]; exact h)
    · right
      have e : b = g := by omega
      have h0 : x g = x 0 := by
        have := hp 0
        rwa [Nat.zero_add] at this
      rw [e, h0] at h
      exact ⟨hi 0 a 0 h1 (by omega) (by rw [Nat.zero_add, Nat.zero_add]; exact h), e⟩
  have uniq : ∀ p q k k2, k < g → k2 < g →
      ((x k = p ∧ x (k + 1) = q) ∨ (x k = q ∧ x (k + 1) = p)) →
      ((x k2 = p ∧ x (k2 + 1) = q) ∨ (x k2 = q ∧ x (k2 + 1) = p)) → k = k2 := by
    intro p q k k2 hk hk2 h1 h2
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rcases hmod k k2 hk (by omega) (a1.trans b1.symm) with h | h <;> omega
    · have c1 := hmod k (k2 + 1) hk (by omega) (a1.trans b2.symm)
      have c2 := hmod k2 (k + 1) hk2 (by omega) (b1.trans a2.symm)
      omega
    · have c1 := hmod k (k2 + 1) hk (by omega) (a1.trans b2.symm)
      have c2 := hmod k2 (k + 1) hk2 (by omega) (b1.trans a2.symm)
      omega
    · rcases hmod k k2 hk (by omega) (a1.trans b1.symm) with h | h <;> omega
  have sel : ∀ p q, ∃ i, ∀ k, k < g →
      ((x k = p ∧ x (k + 1) = q) ∨ (x k = q ∧ x (k + 1) = p)) → k = i := by
    intro p q
    by_cases h : ∃ i, i < g ∧ ((x i = p ∧ x (i + 1) = q) ∨ (x i = q ∧ x (i + 1) = p))
    · obtain ⟨i, hig, hie⟩ := h
      exact ⟨i, fun k hk hke => uniq p q k i hk hig hke hie⟩
    · exact ⟨0, fun k hk hke => absurd ⟨k, hk, hke⟩ h⟩
  obtain ⟨i, hi1⟩ := sel p1 q1
  obtain ⟨j, hj1⟩ := sel p2 q2
  obtain ⟨k, hk2, hk1, hk3⟩ := pow_window2 g hg5
  have hcard : 2 ^ k - g ≤ (((Finset.range g).erase i).erase j).card := by
    have c1 := Finset.pred_card_le_card_erase (s := Finset.range g) (a := i)
    have c2 := Finset.pred_card_le_card_erase (s := (Finset.range g).erase i) (a := j)
    rw [Finset.card_range] at c1
    omega
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hcard
  have hS1 : ∀ t ∈ S, t < g := by
    intro t ht
    have m := hS ht
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at m
    exact m.2.2
  have hS2 : ∀ t ∈ S, ∃ w, G.Adj (x t) w ∧ G.Adj w (x (t + 1)) := by
    intro t ht
    have m := hS ht
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at m
    rcases htri (x t) (x (t + 1)) (ha t) with h | h | h | h | h
    · exact h
    · exact absurd (hi1 t m.2.2 (Or.inl h)) m.2.1
    · exact absurd (hi1 t m.2.2 (Or.inr h)) m.2.1
    · exact absurd (hj1 t m.2.2 (Or.inl h)) m.1
    · exact absurd (hj1 t m.2.2 (Or.inr h)) m.1
  have q := hw S hS1 hS2
  rw [hSc, show g + (2 ^ k - g) = 2 ^ k by omega] at q
  exact ⟨k, hk2, Q_copy (by omega) q⟩

theorem free2_closure
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {n : ℕ} (hn : 5 ≤ n) {x : ℕ → V} (hp : ∀ k, x (k + n) = x k)
    (ha : ∀ k, G.Adj (x k) (x (k + 1)))
    (hi : ∀ a b, a < n → b < n → x a = x b → a = b) (i j : ℕ)
    (ht : ∀ k, k < n → k ≠ i → k ≠ j → ∃ w, G.Adj (x k) w ∧ G.Adj w (x (k + 1))) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨G2, hG2⟩ : ∃ G2 : SimpleGraph V, ∀ u v, G2.Adj u v ↔
      (G.Adj u v ∧ ((∃ w, G.Adj u w ∧ G.Adj w v) ∨ (u = x i ∧ v = x (i + 1)) ∨
        (u = x (i + 1) ∧ v = x i) ∨ (u = x j ∧ v = x (j + 1)) ∨
        (u = x (j + 1) ∧ v = x j))) := by
    refine ⟨SimpleGraph.fromRel (fun u v => G.Adj u v ∧ ((∃ w, G.Adj u w ∧ G.Adj w v) ∨
      (u = x i ∧ v = x (i + 1)) ∨ (u = x (i + 1) ∧ v = x i) ∨ (u = x j ∧ v = x (j + 1)) ∨
      (u = x (j + 1) ∧ v = x j))), fun u v => ?_⟩
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · obtain ⟨h1, h2⟩ := h
        refine ⟨h1.symm, ?_⟩
        rcases h2 with ⟨w, h3, h4⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨w, h4.symm, h3.symm⟩
        · exact Or.inr (Or.inr (Or.inl ⟨e2, e1⟩))
        · exact Or.inr (Or.inl ⟨e2, e1⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e2, e1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e2, e1⟩)))
    · intro h
      exact ⟨G.ne_of_adj h.1, Or.inl h⟩
  have hle : G2 ≤ G := fun u v h => ((hG2 u v).1 h).1
  have hup : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj w v → G2.Adj u v :=
    fun u v w h1 h2 h3 => (hG2 u v).2 ⟨h1, Or.inl ⟨w, h2, h3⟩⟩
  have hedge : ∀ k, k < n → G2.Adj (x k) (x (k + 1)) := by
    intro k hk
    refine (hG2 _ _).2 ⟨ha k, ?_⟩
    by_cases e1 : k = i
    · rw [e1]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    by_cases e2 : k = j
    · rw [e2]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    exact Or.inl (ht k hk e1 e2)
  have h2 : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G2 := by
    refine free2_core ?_ (x i) (x (i + 1)) (x j) (x (j + 1)) ?_
      ⟨n, by omega, x, hi, fun k hk => hedge k (by omega), ?_⟩
    · intro a p b q h1 h2 h3 h4
      exact hc4 a p b q (hle h1) (hle h2) (hle h3) (hle h4)
    · intro u v h
      obtain ⟨huv, hor⟩ := (hG2 u v).1 h
      rcases hor with ⟨w, huw, hwv⟩ | hor
      · exact Or.inl ⟨w, hup u w v huw huv hwv.symm, hup w v u hwv huw.symm huv⟩
      · exact Or.inr hor
    · have t := hedge (n - 1) (by omega)
      rw [show n - 1 + 1 = 0 + n by omega, hp] at t
      exact t
  obtain ⟨k, hk, hc⟩ := h2
  exact ⟨k, hk, hc.trans (IsContained.of_le hle)⟩

theorem line_child : ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ v, ∃ a b c d, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b ∧ H.Adj v c ∧ H.Adj v d ∧
      H.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H := by
  intro W H _ _ hne hdeg hc4 hl
  haveI := hne
  classical
  refine main_tri (fun v => by rw [hdeg v]; norm_num) hc4 ?_
  intro u v huv
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hl u
  have ab := H.ne_of_adj h3
  have cd := H.ne_of_adj h6
  have hsub : (insert a (insert b (insert c (singleton d))) : Finset W) ⊆ H.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : (insert a (insert b (insert c (singleton d))) : Finset W).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ab, h7, h8]),
      Finset.card_insert_of_notMem (by simp [h9, h10]), Finset.card_pair cd]
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [card_neighborFinset_eq_degree, hdeg, hcard])
  have hv : v ∈ (insert a (insert b (insert c (singleton d))) : Finset W) := by
    rw [heq, mem_neighborFinset]
    exact huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨b, h2, h3.symm⟩
  · exact ⟨a, h1, h3⟩
  · exact ⟨d, h5, h6.symm⟩
  · exact ⟨c, h4, h6⟩

end E64L

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4
open SimpleGraph

def H1 : Prop := ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∃ v, ∀ a b, H.Adj v a → H.Adj v b → ¬ H.Adj a b) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

def H2 : Prop := ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b) →
    (∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) → (∀ k, H.Adj (x k) (x (k + 1))) →
      (∀ a b, a < n → b < n → x a = x b → a = b) →
      ∃ i j k, i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (¬ ∃ w, H.Adj (x i) w ∧ H.Adj w (x (i + 1))) ∧
        (¬ ∃ w, H.Adj (x j) w ∧ H.Adj w (x (j + 1))) ∧
        (¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1)))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos64_erdos_64_R1_H2_R2.H2
  intro W H _ _ hne hdeg hc4
  by_cases hv : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ H.Adj a b
  · by_cases hcyc : ∀ n, 5 ≤ n → ∀ x : ℕ → W, (∀ k, x (k + n) = x k) →
        (∀ k, H.Adj (x k) (x (k + 1))) → (∀ a b, a < n → b < n → x a = x b → a = b) →
        ∃ i j k, i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          (¬ ∃ w, H.Adj (x i) w ∧ H.Adj w (x (i + 1))) ∧
          (¬ ∃ w, H.Adj (x j) w ∧ H.Adj w (x (j + 1))) ∧
          (¬ ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1)))
    · exact h2 W H hne hdeg hc4 hv hcyc
    · by_contra hgoal
      apply hcyc
      intro n hn x hp ha hi
      by_contra hk
      apply hgoal
      have key : ∃ i j, ∀ k, k < n → k ≠ i → k ≠ j →
          ∃ w, H.Adj (x k) w ∧ H.Adj w (x (k + 1)) := by
        by_cases A : ∃ i, i < n ∧ ¬ ∃ w, H.Adj (x i) w ∧ H.Adj w (x (i + 1))
        · obtain ⟨i, hin, hif⟩ := A
          by_cases B : ∃ j, j < n ∧ j ≠ i ∧ ¬ ∃ w, H.Adj (x j) w ∧ H.Adj w (x (j + 1))
          · obtain ⟨j, hjn, hji, hjf⟩ := B
            refine ⟨i, j, fun k hkn e1 e2 => ?_⟩
            by_contra hw
            exact hk ⟨i, j, k, hin, hjn, hkn, fun e => hji e.symm, fun e => e1 e.symm,
              fun e => e2 e.symm, hif, hjf, hw⟩
          · refine ⟨i, i, fun k hkn e1 _ => ?_⟩
            by_contra hw
            exact B ⟨k, hkn, e1, hw⟩
        · refine ⟨0, 0, fun k hkn _ _ => ?_⟩
          by_contra hw
          exact A ⟨k, hkn, hw⟩
      obtain ⟨i, j, ht⟩ := key
      exact E64L.free2_closure hc4 hn hp ha hi i j ht
  · apply h1 W H hne hdeg hc4
    obtain ⟨v, hv⟩ := not_forall.mp hv
    exact ⟨v, fun a b ha hb hab => hv ⟨a, b, ha, hb, hab⟩⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R4
