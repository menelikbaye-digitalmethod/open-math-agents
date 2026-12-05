import OMAStatements.S_arxiv_2606_02870
import Mathlib

/-!
arXiv:2606.02870, Theorems 3.1 and 3.3: explicit positive integral points.

Type `B_n` (`n ≥ 3`). Put `t = ⌊n/2⌋`, `s = n - t - 2` (so `t = s+1` or `t = s+2`), `m = t + 2`,
`F = Nat.fib` and `G(s,u) = F(2u+2) F(2s+4) + F(2u) F(2s+5)`. Take
`x₁ = F(n+2)`, `x_i = G(s, m-i)` for `2 ≤ i ≤ m`, `x_i = F(2(n-i)+4)` for `m ≤ i ≤ n`
(the two agree at `i = m`), and `y₁ = F(n+1)`, `y₂ = 2`, `y_m = 5`, `y_i = 3` otherwise.
`G(s,·)` satisfies `G(u+2) + G(u) = 3 G(u+1)` and `F(k+4) + F(k) = 3 F(k+2)`, which give the middle
equations; the junction is `5 F(2s+4) = G(s,1) + F(2s+2)`; the first two equations reduce to
the even Cassini identity `F(2s+1) F(2s+2) = F(2s) F(2s+3) + 1`. Then `x₂ = F(n+1)F(n+2) - 1` is the
largest coordinate. Type `D_n` (`n ≥ 4`) is the `B_{n-1}` point with its first coordinate
doubled: `(x₁, x₁, x₂, …, x_{n-1}; y₁, y₁, y₂, …, y_{n-1})`.
-/

namespace V26Frieze

open Nat OMA.S_arxiv_2606_02870

lemma f3 (k : ℕ) : fib (k + 4) + fib k = 3 * fib (k + 2) := by
  have h1 : fib (k + 4) = fib (k + 2) + fib (k + 3) := Nat.fib_add_two
  have h2 : fib (k + 3) = fib (k + 1) + fib (k + 2) := Nat.fib_add_two
  have h3 : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
  omega

lemma fx (s : ℕ) : fib (2*s+2) = fib (2*s) + fib (2*s+1) ∧
    fib (2*s+3) = fib (2*s) + 2 * fib (2*s+1) ∧
    fib (2*s+4) = 2 * fib (2*s) + 3 * fib (2*s+1) ∧
    fib (2*s+5) = 3 * fib (2*s) + 5 * fib (2*s+1) ∧
    fib (2*s+6) = 5 * fib (2*s) + 8 * fib (2*s+1) := by
  have h2 : fib (2*s+2) = fib (2*s) + fib (2*s+1) := Nat.fib_add_two
  have h3 : fib (2*s+3) = fib (2*s+1) + fib (2*s+2) := Nat.fib_add_two
  have h4 : fib (2*s+4) = fib (2*s+2) + fib (2*s+3) := Nat.fib_add_two
  have h5 : fib (2*s+5) = fib (2*s+3) + fib (2*s+4) := Nat.fib_add_two
  have h6 : fib (2*s+6) = fib (2*s+4) + fib (2*s+5) := Nat.fib_add_two
  omega

lemma cass (s : ℕ) : fib (2*s+1) * fib (2*s+2) = fib (2*s) * fib (2*s+3) + 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show 2*(s+1)+1 = 2*s+3 by ring, show 2*(s+1)+2 = 2*s+4 by ring,
      show 2*(s+1)+3 = 2*s+5 by ring, show 2*(s+1) = 2*s+2 by ring]
    obtain ⟨h2, h3, h4, h5, -⟩ := fx s
    rw [h2, h3] at ih
    rw [h2, h3, h4, h5]
    nlinarith [ih]

def G (s u : ℕ) : ℕ := fib (2*u+2) * fib (2*s+4) + fib (2*u) * fib (2*s+5)

lemma G_zero (s : ℕ) : G s 0 = fib (2*s+4) := by simp [G]

lemma G_one (s : ℕ) : G s 1 = 3 * fib (2*s+4) + fib (2*s+5) := by
  show fib 4 * fib (2*s+4) + fib 2 * fib (2*s+5) = 3 * fib (2*s+4) + fib (2*s+5)
  rw [show fib 4 = 3 by decide, show fib 2 = 1 by decide]
  ring

lemma G_pos (s u : ℕ) : 0 < G s u := by
  unfold G
  have h1 := Nat.fib_pos.mpr (show 0 < 2*u+2 by omega)
  have h2 := Nat.fib_pos.mpr (show 0 < 2*s+4 by omega)
  have := Nat.mul_pos h1 h2
  omega

lemma G_rec (s u : ℕ) : G s (u+2) + G s u = 3 * G s (u+1) := by
  unfold G
  rw [show 2*(u+2)+2 = 2*u+6 by ring, show 2*(u+2) = 2*u+4 by ring,
    show 2*(u+1)+2 = 2*u+4 by ring, show 2*(u+1) = 2*u+2 by ring]
  have h1 : fib (2*u+6) + fib (2*u+2) = 3 * fib (2*u+4) := f3 (2*u+2)
  have h2 : fib (2*u+4) + fib (2*u) = 3 * fib (2*u+2) := f3 (2*u)
  have h1' : (fib (2*u+6) + fib (2*u+2)) * fib (2*s+4) = 3 * fib (2*u+4) * fib (2*s+4) := by
    rw [h1]
  have h2' : (fib (2*u+4) + fib (2*u)) * fib (2*s+5) = 3 * fib (2*u+2) * fib (2*s+5) := by
    rw [h2]
  nlinarith [h1', h2']

lemma G_succ_le (s u : ℕ) : G s u ≤ G s (u+1) := by
  unfold G
  rw [show 2*(u+1)+2 = 2*u+4 by ring, show 2*(u+1) = 2*u+2 by ring]
  have h1 : fib (2*u+2) ≤ fib (2*u+4) := Nat.fib_mono (by omega)
  have h2 : fib (2*u) ≤ fib (2*u+2) := Nat.fib_mono (by omega)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)

lemma G_mono (s : ℕ) : Monotone (G s) := monotone_nat_of_le_succ (G_succ_le s)

lemma J (s : ℕ) : fib (2*s+4) * 5 = G s 1 + fib (2*s+2) := by
  rw [G_one]
  have h4 : fib (2*s+4) = fib (2*s+2) + fib (2*s+3) := Nat.fib_add_two
  have h5 : fib (2*s+5) = fib (2*s+3) + fib (2*s+4) := Nat.fib_add_two
  omega

lemma I1odd (s : ℕ) : G s (s+1) + 1 = fib (2*s+4) * fib (2*s+5) := by
  unfold G
  rw [show 2*(s+1)+2 = 2*s+4 by ring, show 2*(s+1) = 2*s+2 by ring]
  obtain ⟨h2, h3, h4, h5, -⟩ := fx s
  have hc := cass s
  rw [h2, h3] at hc
  rw [h4, h5, h2]
  nlinarith [hc]

lemma I2odd (s : ℕ) : 2 * G s (s+1) = fib (2*s+5) ^ 2 + G s s := by
  unfold G
  rw [show 2*(s+1)+2 = 2*s+4 by ring, show 2*(s+1) = 2*s+2 by ring]
  obtain ⟨h2, h3, h4, h5, -⟩ := fx s
  rw [h4, h5, h2]
  ring

lemma I1even (s : ℕ) : G s (s+2) + 1 = fib (2*s+5) * fib (2*s+6) := by
  unfold G
  rw [show 2*(s+2)+2 = 2*s+6 by ring, show 2*(s+2) = 2*s+4 by ring]
  obtain ⟨h2, h3, h4, h5, h6⟩ := fx s
  have hc := cass s
  rw [h2, h3] at hc
  rw [h6, h4, h5]
  nlinarith [hc]

lemma I2even (s : ℕ) : 2 * G s (s+2) = fib (2*s+6) ^ 2 + G s (s+1) := by
  unfold G
  rw [show 2*(s+2)+2 = 2*s+6 by ring, show 2*(s+2) = 2*s+4 by ring,
    show 2*(s+1)+2 = 2*s+4 by ring, show 2*(s+1) = 2*s+2 by ring]
  obtain ⟨h2, h3, h4, h5, h6⟩ := fx s
  rw [h6, h4, h5, h2]
  ring

def bx (n i : ℕ) : ℕ :=
  if i = 1 then fib (n+2) else if i ≤ n/2+2 then G (n - n/2 - 2) (n/2+2-i) else fib (2*(n-i)+4)

def bY (n i : ℕ) : ℕ :=
  if i = 1 then fib (n+1) else if i = 2 then 2 else if i = n/2+2 then 5 else 3

lemma bx_one (n : ℕ) : bx n 1 = fib (n+2) := by simp [bx]

lemma bx_left (n i t s : ℕ) (ht : n / 2 = t) (hs : s + t + 2 = n) (h2 : 2 ≤ i)
    (hm : i ≤ t + 2) : bx n i = G s (t + 2 - i) := by
  unfold bx
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1 <;> omega

lemma bx_right (n i t s : ℕ) (ht : n / 2 = t) (hs : s + t + 2 = n) (hm : t + 2 < i) :
    bx n i = fib (2*(n-i)+4) := by
  unfold bx
  rw [if_neg (by omega), if_neg (by omega)]

lemma bx_R (n i t s : ℕ) (ht : n / 2 = t) (hs : s + t + 2 = n) (hm : t + 2 ≤ i) :
    bx n i = fib (2*(n-i)+4) := by
  rcases Nat.eq_or_lt_of_le hm with h | h
  · subst h
    rw [bx_left n (t+2) t s ht hs (by omega) le_rfl, Nat.sub_self, G_zero]
    congr 1
    omega
  · exact bx_right n i t s ht hs h

lemma bY_one (n : ℕ) : bY n 1 = fib (n+1) := by simp [bY]

lemma bY_two (n : ℕ) : bY n 2 = 2 := by simp [bY]

lemma bY_mid (n t : ℕ) (ht : n / 2 = t) (h1 : 1 ≤ t) : bY n (t+2) = 5 := by
  unfold bY
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma bY_other (n i t : ℕ) (ht : n / 2 = t) (h3 : 3 ≤ i) (hne : i ≠ t + 2) : bY n i = 3 := by
  unfold bY
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma B_main (n : ℕ) (hn : 3 ≤ n) :
    IsBnPoint n (bx n) (bY n) ∧ bx n 2 = fib (n+1) * fib (n+2) - 1 ∧
      ∀ i, 1 ≤ i → i ≤ n → bx n i ≤ bx n 2 ∧ bY n i ≤ bx n 2 := by
  obtain ⟨t, ht⟩ : ∃ t, n / 2 = t := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s + t + 2 = n := ⟨n - t - 2, by omega⟩
  have ht1 : 1 ≤ t := by omega
  have hx2 : bx n 2 = G s t := by
    rw [bx_left n 2 t s ht hs le_rfl (by omega)]
    congr 1 <;> omega
  have hx3 : bx n 3 = G s (t-1) := by
    rw [bx_left n 3 t s ht hs (by omega) (by omega)]
    congr 1 <;> omega
  have hI : G s t + 1 = fib (n+1) * fib (n+2) ∧ 2 * G s t = fib (n+2) ^ 2 + G s (t-1) := by
    have hpar : t = s + 1 ∨ t = s + 2 := by omega
    rcases hpar with h | h
    · subst h
      have hn' : n = 2*s+3 := by omega
      subst hn'
      rw [show 2*s+3+1 = 2*s+4 by ring, show 2*s+3+2 = 2*s+5 by ring, show s+1-1 = s by omega]
      exact ⟨I1odd s, I2odd s⟩
    · subst h
      have hn' : n = 2*s+4 := by omega
      subst hn'
      rw [show 2*s+4+1 = 2*s+5 by ring, show 2*s+4+2 = 2*s+6 by ring, show s+2-1 = s+1 by omega]
      exact ⟨I1even s, I2even s⟩
  have hf1 : 3 ≤ fib (n+1) := by
    have : fib 4 ≤ fib (n+1) := Nat.fib_mono (by omega)
    have h4 : fib 4 = 3 := by decide
    omega
  have hf2 : 5 ≤ fib (n+2) := by
    have : fib 5 ≤ fib (n+2) := Nat.fib_mono (by omega)
    have h5 : fib 5 = 5 := by decide
    omega
  have hG14 : 14 ≤ G s t := by
    have h1 : G s 1 ≤ G s t := G_mono s ht1
    rw [G_one] at h1
    have h4 : 3 ≤ fib (2*s+4) := by
      have : fib 4 ≤ fib (2*s+4) := Nat.fib_mono (by omega)
      have h4 : fib 4 = 3 := by decide
      omega
    have h5 : 5 ≤ fib (2*s+5) := by
      have : fib 5 ≤ fib (2*s+5) := Nat.fib_mono (by omega)
      have h5 : fib 5 = 5 := by decide
      omega
    omega
  have hGf1 : fib (n+1) ≤ G s t := by nlinarith [hI.1]
  have hGf2 : fib (n+2) ≤ G s t := by nlinarith [hI.1]
  refine ⟨⟨?pos, ?e1, ?e2, ?e3, ?e4⟩, ?x2, ?mx⟩
  case pos =>
    intro i hi1 hin
    constructor
    · rcases Nat.lt_or_ge (t+2) i with h | h
      · rw [bx_right n i t s ht hs h]
        exact Nat.fib_pos.mpr (by omega)
      · rcases Nat.eq_or_lt_of_le hi1 with h1 | h1
        · subst h1
          rw [bx_one]
          exact Nat.fib_pos.mpr (by omega)
        · rw [bx_left n i t s ht hs h1 h]
          exact G_pos s _
    · by_cases h1 : i = 1
      · subst h1
        rw [bY_one]
        exact Nat.fib_pos.mpr (by omega)
      · by_cases h2 : i = 2
        · subst h2
          rw [bY_two]
          norm_num
        · by_cases h3 : i = t + 2
          · subst h3
            rw [bY_mid n t ht ht1]
            norm_num
          · rw [bY_other n i t ht (by omega) h3]
            norm_num
  case e1 =>
    rw [bx_one, bY_one, hx2, hI.1, mul_comm]
  case e2 =>
    rw [hx2, bY_two, bx_one, hx3, mul_comm]
    exact hI.2
  case e3 =>
    intro i hi3 hin
    rcases Nat.lt_or_ge i (t+2) with h | h
    · rw [bY_other n i t ht hi3 (by omega), bx_left n i t s ht hs (by omega) (by omega),
        bx_left n (i-1) t s ht hs (by omega) (by omega),
        bx_left n (i+1) t s ht hs (by omega) (by omega)]
      rw [show t + 2 - i = (t + 1 - i) + 1 by omega, show t + 2 - (i - 1) = (t + 1 - i) + 2 by omega,
        show t + 2 - (i + 1) = t + 1 - i by omega]
      have := G_rec s (t + 1 - i)
      omega
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'
        rw [bY_mid n t ht ht1, bx_R n (t+2) t s ht hs le_rfl,
          bx_left n (t+2-1) t s ht hs (by omega) (by omega),
          bx_right n (t+2+1) t s ht hs (by omega)]
        rw [show 2 * (n - (t + 2)) + 4 = 2 * s + 4 by omega, show t + 2 - (t + 2 - 1) = 1 by omega,
          show 2 * (n - (t + 2 + 1)) + 4 = 2 * s + 2 by omega]
        exact J s
      · rw [bY_other n i t ht hi3 (by omega), bx_right n i t s ht hs h',
          bx_R n (i-1) t s ht hs (by omega), bx_right n (i+1) t s ht hs (by omega)]
        rw [show 2 * (n - i) + 4 = (2 * (n - i) + 2) + 2 by omega,
          show 2 * (n - (i - 1)) + 4 = (2 * (n - i) + 2) + 4 by omega,
          show 2 * (n - (i + 1)) + 4 = 2 * (n - i) + 2 by omega]
        have := f3 (2 * (n - i) + 2)
        omega
  case e4 =>
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      have hnt : n = t + 2 := by omega
      rw [hnt, bY_mid (t+2) t (by omega) ht1, bx_R (t+2) (t+2) t 0 (by omega) (by omega) le_rfl,
        bx_left (t+2) (t+2-1) t 0 (by omega) (by omega) (by omega) (by omega)]
      rw [show 2 * (t + 2 - (t + 2)) + 4 = 4 by omega, show t + 2 - (t + 2 - 1) = 1 by omega, G_one]
      decide
    · rw [bY_other n n t ht hn (by omega), bx_R n n t s ht hs (by omega),
        bx_R n (n-1) t s ht hs (by omega)]
      rw [show 2 * (n - n) + 4 = 4 by omega, show 2 * (n - (n - 1)) + 4 = 6 by omega]
      decide
  case x2 =>
    rw [hx2]
    omega
  case mx =>
    intro i hi1 hin
    rw [hx2]
    constructor
    · rcases Nat.lt_or_ge (t+2) i with h | h
      · rw [bx_right n i t s ht hs h]
        have h1 : fib (2*(n-i)+4) ≤ fib (2*s+4) := Nat.fib_mono (by omega)
        have h2 : G s 0 ≤ G s t := G_mono s (Nat.zero_le t)
        rw [G_zero] at h2
        omega
      · rcases Nat.eq_or_lt_of_le hi1 with h1 | h1
        · subst h1
          rw [bx_one]
          exact hGf2
        · rw [bx_left n i t s ht hs h1 h]
          exact G_mono s (by omega)
    · by_cases h1 : i = 1
      · subst h1
        rw [bY_one]
        exact hGf1
      · by_cases h2 : i = 2
        · subst h2
          rw [bY_two]
          omega
        · by_cases h3 : i = t + 2
          · subst h3
            rw [bY_mid n t ht ht1]
            omega
          · rw [bY_other n i t ht (by omega) h3]
            omega

def dx (n i : ℕ) : ℕ := if i ≤ 2 then bx (n-1) 1 else bx (n-1) (i-1)

def dy (n i : ℕ) : ℕ := if i ≤ 2 then bY (n-1) 1 else bY (n-1) (i-1)

lemma dx_le (n i : ℕ) (h : i ≤ 2) : dx n i = bx (n-1) 1 := by
  unfold dx; rw [if_pos h]

lemma dx_gt (n i : ℕ) (h : 2 < i) : dx n i = bx (n-1) (i-1) := by
  unfold dx; rw [if_neg (by omega)]

lemma dy_le (n i : ℕ) (h : i ≤ 2) : dy n i = bY (n-1) 1 := by
  unfold dy; rw [if_pos h]

lemma dy_gt (n i : ℕ) (h : 2 < i) : dy n i = bY (n-1) (i-1) := by
  unfold dy; rw [if_neg (by omega)]

lemma D_main (n : ℕ) (hn : 4 ≤ n) :
    IsDnPoint n (dx n) (dy n) ∧ dx n 3 = fib n * fib (n+1) - 1 ∧
      ∀ i, 1 ≤ i → i ≤ n → dx n i ≤ dx n 3 ∧ dy n i ≤ dx n 3 := by
  obtain ⟨⟨hpos, he1, he2, he3, he4⟩, hx2, hmx⟩ := B_main (n-1) (by omega)
  have hx3 : dx n 3 = bx (n-1) 2 := dx_gt n 3 (by omega)
  refine ⟨⟨?pos, ?e1, ?e2, ?e3, ?e3', ?e4⟩, ?x3, ?mx⟩
  case pos =>
    intro i hi1 hin
    by_cases h : i ≤ 2
    · rw [dx_le n i h, dy_le n i h]
      exact hpos 1 le_rfl (by omega)
    · rw [dx_gt n i (by omega), dy_gt n i (by omega)]
      exact hpos (i-1) (by omega) (by omega)
  case e1 =>
    rw [dx_le n 1 (by omega), dy_le n 1 (by omega), hx3]
    exact he1
  case e2 =>
    rw [dx_le n 2 (by omega), dy_le n 2 (by omega), hx3]
    exact he1
  case e3 =>
    rw [hx3, dy_gt n 3 (by omega), dx_le n 1 (by omega), dx_le n 2 (by omega),
      dx_gt n 4 (by omega)]
    rw [he2, sq]
  case e3' =>
    intro i hi4 hin
    rw [dx_gt n i (by omega), dy_gt n i (by omega), dx_gt n (i-1) (by omega),
      dx_gt n (i+1) (by omega)]
    have := he3 (i-1) (by omega) (by omega)
    rw [show i - 1 - 1 = i - 1 - 1 from rfl, show i + 1 - 1 = i - 1 + 1 by omega]
    exact this
  case e4 =>
    rw [dx_gt n n (by omega), dy_gt n n (by omega), dx_gt n (n-1) (by omega)]
    rw [show n - 1 - 1 = n - 1 - 1 from rfl]
    exact he4
  case x3 =>
    rw [hx3, hx2]
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
  case mx =>
    intro i hi1 hin
    rw [hx3]
    by_cases h : i ≤ 2
    · rw [dx_le n i h, dy_le n i h]
      exact hmx 1 le_rfl (by omega)
    · rw [dx_gt n i (by omega), dy_gt n i (by omega)]
      exact hmx (i-1) (by omega) (by omega)

end V26Frieze

open V26Frieze in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02870.main := by
  refine ⟨fun n hn => ⟨bx n, bY n, B_main n hn⟩, fun n hn => ⟨dx n, dy n, D_main n hn⟩⟩
