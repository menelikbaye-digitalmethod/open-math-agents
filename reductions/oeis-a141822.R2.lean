import OMAStatements.S_oeis_a141822

/-!
# Zaremba's conjecture (bound 5): the folding construction (OEIS A141822)

`OMA.S_oeis_a141822.main` says that every `n ≥ 2` has some `k` with `0 < k < n`, `gcd(k, n) = 1`
and every partial quotient of `k/n` (Euclidean algorithm, `cfMax`) at most `5`.

Continuants are written with the pair fold `step a (p, q) = (a * p + q, p)`:
`K(w) = (w.foldr step (1, 0)).1`, and `(w.foldr step (1, 0)).2` is the continuant of `w` minus
its first entry, so `(w.foldr step (1, 0)).2 / (w.foldr step (1, 0)).1 = [0; w]`.

What this file proves (no hypothesis needed for 1-3):
1. Bridge to `cfMax`: if every entry of `w` is in `[1, 5]` and the last one is at least `2`, then
   `k = (w.foldr step (1, 0)).2` is a Zaremba witness for `n = K(w)`: the Euclidean algorithm on
   `(n, k)` returns exactly the entries of `w`.
2. Zero merge: `K(A ++ [a, 0, 1] ++ B) = K(A ++ [a + 1] ++ B)`.
3. Nineteen explicit base words.
4. From the folding identity `H1` (the folding lemma for continued fractions): the set of `n`
   that have a word `d :: u ++ [c]` with entries in `[1, 5]` and `d, c ∈ [2, 4]` is closed under
   `n ↦ x * n ^ 2` for `x ∈ {1, 2, 3, 5, 6}` (the folded word keeps `d` at both ends).
   By induction on the exponents this covers every `2 ^ a * 3 ^ b ≥ 8` and every `5 ^ c` with
   `c ≥ 1`; with `2, 3, 4, 6` done by hand, Zaremba's bound `5` holds for every `3`-smooth
   `n ≥ 2` and every power of `5`. This contains the families `2 ^ m`, `3 ^ m`, `5 ^ m` of
   Niederreiter (Monatsh. Math. 101 (1986), who has the sharper bounds 3, 3, 4).

Hypotheses:
* `H1`: the folding identity `K(u ++ [c + 1, y, 1, c] ++ reverse u) = (y + 1) * K(u ++ [c + 1]) ^ 2`
  for all lists `u` and all `c, y` (the folding lemma for continued fractions, see van der Poorten
  and Shallit, Folded continued fractions, J. Number Theory 40 (1992); it is a lemma about continuants
  only, not about Zaremba's conjecture).
* `H2`: Zaremba's bound `5` for every `n ≥ 2` that is neither of the form `2 ^ a * 3 ^ b` nor a power
  of `5` (the open part; Huang, Geom. Funct. Anal. 25 (2015), proves the bound `5` for a set of `n`
  of density one, improving the bound `50` of Bourgain and Kontorovich).
-/

namespace OMA.R_oeis_a141822_R2

open OMA.S_oeis_a141822

/-- The pair fold is linear in its starting pair. -/
private theorem foldr_lin (l : List ℕ) (s t : ℕ) :
    l.foldr (fun a p => (a * p.1 + p.2, p.1)) (s, t) =
      (s * (l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 +
          t * (l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((0 : ℕ), (1 : ℕ))).1,
        s * (l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).2 +
          t * (l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((0 : ℕ), (1 : ℕ))).2) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih]
    ext <;> dsimp only <;> ring

/-- Zero merge: the entries `a, 0, 1` can be replaced by `a + 1`. -/
private theorem zero_merge (A B : List ℕ) (a : ℕ) :
    ((A ++ [a, 0, 1] ++ B).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 =
      ((A ++ [a + 1] ++ B).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 := by
  rw [List.foldr_append, List.foldr_append, List.foldr_append, List.foldr_append]
  congr 2
  simp only [List.foldr_cons, List.foldr_nil]
  ext <;> dsimp only <;> ring

/-- Bridge to `cfMax`: a word with entries in `[1, 5]` ending in an entry `c ∈ [2, 5]` gives a
Zaremba witness for its continuant. -/
private theorem bridge (c : ℕ) (hc2 : 2 ≤ c) (hc5 : c ≤ 5) :
    ∀ v : List ℕ, (∀ a ∈ v, 1 ≤ a ∧ a ≤ 5) →
      0 < ((v ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).2 ∧
      ((v ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).2 <
        ((v ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 ∧
      Nat.Coprime ((v ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).2
        ((v ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 ∧
      cfMax ((v ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).2
        ((v ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 ≤ 5 := by
  intro v
  induction v with
  | nil =>
    intro _
    simp only [List.nil_append, List.foldr_cons, List.foldr_nil, mul_one, add_zero]
    refine ⟨Nat.one_pos, by omega, Nat.coprime_one_left c, ?_⟩
    rw [cfMax, Nat.div_one, Nat.mod_one, cfMax]
    omega
  | cons a v ih =>
    intro hv
    have ha := hv a (by simp)
    obtain ⟨h0, hlt, hcop, hmax⟩ := ih (fun b hb => hv b (by simp [hb]))
    rw [List.cons_append, List.foldr_cons]
    generalize hP : (v ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ)) = P
      at h0 hlt hcop hmax
    obtain ⟨p, q⟩ := P
    dsimp only at h0 hlt hcop hmax ⊢
    have hp : 0 < p := by omega
    refine ⟨hp, ?_, ?_, ?_⟩
    · nlinarith
    · rw [Nat.coprime_comm, Nat.Coprime, show a * p + q = q + a * p by ring,
        Nat.gcd_add_mul_right_left]
      exact hcop
    · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
      rw [cfMax]
      have hdiv : (a * (m + 1) + q) / (m + 1) = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m), Nat.div_eq_of_lt hlt]
        simp
      have hmod : (a * (m + 1) + q) % (m + 1) = q := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod]
      exact max_le ha.2 hmax

/-- A word with entries in `[1, 5]` and last entry in `[2, 5]` gives Zaremba's bound for its
continuant. -/
private theorem zar_of_word (v : List ℕ) (c n : ℕ) (hc2 : 2 ≤ c) (hc5 : c ≤ 5)
    (hv : ∀ a ∈ v, 1 ≤ a ∧ a ≤ 5)
    (hn : ((v ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 = n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5 := by
  obtain ⟨h0, hlt, hcop, hmax⟩ := bridge c hc2 hc5 v hv
  rw [hn] at hlt hcop hmax
  exact ⟨_, h0, hlt, hcop, hmax⟩

/-- A strong word for `n` (entries in `[1, 5]`, first and last entry in `[2, 4]`) gives Zaremba's
bound for `n`. -/
private theorem zar_of_strong (n : ℕ)
    (h : ∃ d c : ℕ, ∃ u : List ℕ, 2 ≤ d ∧ d ≤ 4 ∧ 2 ≤ c ∧ c ≤ 4 ∧ (∀ a ∈ u, 1 ≤ a ∧ a ≤ 5) ∧
      ((d :: u ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 = n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5 := by
  obtain ⟨d, c, u, hd2, hd4, hc2, hc4, hu, hn⟩ := h
  refine zar_of_word (d :: u) c n hc2 (by omega) ?_ (by simpa using hn)
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · omega
  · exact hu a ha

/-- Folding a strong word with a middle entry `y ∈ [1, 5]` multiplies its continuant by `y + 1`
after squaring, and keeps it strong. -/
private theorem strong_fold
    (hF : ∀ (u : List ℕ) (c y : ℕ),
      ((u ++ [c + 1, y, 1, c] ++ u.reverse).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 =
        (y + 1) * ((u ++ [c + 1]).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 ^ 2)
    (y r : ℕ) (hy1 : 1 ≤ y) (hy5 : y ≤ 5)
    (h : ∃ d c : ℕ, ∃ u : List ℕ, 2 ≤ d ∧ d ≤ 4 ∧ 2 ≤ c ∧ c ≤ 4 ∧ (∀ a ∈ u, 1 ≤ a ∧ a ≤ 5) ∧
      ((d :: u ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 = r) :
    ∃ d c : ℕ, ∃ u : List ℕ, 2 ≤ d ∧ d ≤ 4 ∧ 2 ≤ c ∧ c ≤ 4 ∧ (∀ a ∈ u, 1 ≤ a ∧ a ≤ 5) ∧
      ((d :: u ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 =
        (y + 1) * r ^ 2 := by
  obtain ⟨d, c, u, hd2, hd4, hc2, hc4, hu, hr⟩ := h
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  refine ⟨d, d, u ++ [e + 1, y, 1, e] ++ u.reverse, hd2, hd4, hd2, hd4, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
      or_false] at ha
    rcases ha with ((ha | ha | ha | ha | ha) | ha)
    · exact hu a ha
    · omega
    · omega
    · omega
    · omega
    · exact hu a ha
  · have key := hF (d :: u) e y
    have e1 : (d :: (u ++ [e + 1, y, 1, e] ++ u.reverse)) ++ [d] =
        (d :: u) ++ [e + 1, y, 1, e] ++ (d :: u).reverse := by
      simp [List.reverse_cons, List.append_assoc]
    rw [e1, key, hr]

/-- Folding with middle entry `0` and merging squares the continuant of a strong word and keeps it
strong (the last entry `c ≤ 4` becomes `c + 1 ≤ 5`). -/
private theorem strong_sq
    (hF : ∀ (u : List ℕ) (c y : ℕ),
      ((u ++ [c + 1, y, 1, c] ++ u.reverse).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 =
        (y + 1) * ((u ++ [c + 1]).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 ^ 2)
    (r : ℕ)
    (h : ∃ d c : ℕ, ∃ u : List ℕ, 2 ≤ d ∧ d ≤ 4 ∧ 2 ≤ c ∧ c ≤ 4 ∧ (∀ a ∈ u, 1 ≤ a ∧ a ≤ 5) ∧
      ((d :: u ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 = r) :
    ∃ d c : ℕ, ∃ u : List ℕ, 2 ≤ d ∧ d ≤ 4 ∧ 2 ≤ c ∧ c ≤ 4 ∧ (∀ a ∈ u, 1 ≤ a ∧ a ≤ 5) ∧
      ((d :: u ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 =
        r ^ 2 := by
  obtain ⟨d, c, u, hd2, hd4, hc2, hc4, hu, hr⟩ := h
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  refine ⟨d, d, u ++ [e + 2, e] ++ u.reverse, hd2, hd4, hd2, hd4, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
      or_false] at ha
    rcases ha with ((ha | ha | ha) | ha)
    · exact hu a ha
    · omega
    · omega
    · exact hu a ha
  · have key := hF (d :: u) e 0
    rw [zero_add, one_mul] at key
    have hm := zero_merge (d :: u) ([e] ++ (d :: u).reverse) (e + 1)
    have e1 : (d :: (u ++ [e + 2, e] ++ u.reverse)) ++ [d] =
        (d :: u) ++ [e + 1 + 1] ++ ([e] ++ (d :: u).reverse) := by
      simp [List.reverse_cons, List.append_assoc]
    have e2 : (d :: u) ++ [e + 1, 0, 1] ++ ([e] ++ (d :: u).reverse) =
        (d :: u) ++ [e + 1, 0, 1, e] ++ (d :: u).reverse := by
      simp [List.append_assoc]
    rw [e1, ← hm, e2, key, hr]

/-- `strong_fold` with the factor `x = y + 1 ∈ [2, 6]` written directly. -/
private theorem strong_mul
    (hF : ∀ (u : List ℕ) (c y : ℕ),
      ((u ++ [c + 1, y, 1, c] ++ u.reverse).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 =
        (y + 1) * ((u ++ [c + 1]).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 ^ 2)
    (x r : ℕ) (hx2 : 2 ≤ x) (hx6 : x ≤ 6)
    (h : ∃ d c : ℕ, ∃ u : List ℕ, 2 ≤ d ∧ d ≤ 4 ∧ 2 ≤ c ∧ c ≤ 4 ∧ (∀ a ∈ u, 1 ≤ a ∧ a ≤ 5) ∧
      ((d :: u ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 = r) :
    ∃ d c : ℕ, ∃ u : List ℕ, 2 ≤ d ∧ d ≤ 4 ∧ 2 ≤ c ∧ c ≤ 4 ∧ (∀ a ∈ u, 1 ≤ a ∧ a ≤ 5) ∧
      ((d :: u ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 =
        x * r ^ 2 := by
  have := strong_fold hF (x - 1) r (by omega) (by omega) h
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ x)] at this

/-- Every `2 ^ a * 3 ^ b ≥ 8` has a strong word (induction on `a + b`, folding with `x ∈ {1, 2, 3, 6}`
from `2 ^ (a / 2) * 3 ^ (b / 2)`; nineteen base words for `a ≤ 5`, `b ≤ 3`). -/
private theorem strong_smooth
    (hF : ∀ (u : List ℕ) (c y : ℕ),
      ((u ++ [c + 1, y, 1, c] ++ u.reverse).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 =
        (y + 1) * ((u ++ [c + 1]).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 ^ 2) :
    ∀ s a b : ℕ, a + b = s → 8 ≤ 2 ^ a * 3 ^ b →
    ∃ d c : ℕ, ∃ u : List ℕ, 2 ≤ d ∧ d ≤ 4 ∧ 2 ≤ c ∧ c ≤ 4 ∧ (∀ a ∈ u, 1 ≤ a ∧ a ≤ 5) ∧
      ((d :: u ++ [c]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 =
        2 ^ a * 3 ^ b := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro a b hs h8
  by_cases hab : a ≤ 5 ∧ b ≤ 3
  · obtain ⟨ha, hb⟩ := hab
    interval_cases a <;> interval_cases b <;> norm_num at h8 <;>
      first
      | exact ⟨2, 2, [1], by decide⟩
      | exact ⟨4, 2, [], by decide⟩
      | exact ⟨2, 2, [2], by decide⟩
      | exact ⟨2, 2, [3], by decide⟩
      | exact ⟨3, 2, [1, 1], by decide⟩
      | exact ⟨4, 4, [1], by decide⟩
      | exact ⟨3, 2, [2, 1], by decide⟩
      | exact ⟨4, 3, [1, 1], by decide⟩
      | exact ⟨3, 2, [3, 1], by decide⟩
      | exact ⟨4, 3, [2, 1], by decide⟩
      | exact ⟨3, 2, [5, 1], by decide⟩
      | exact ⟨4, 4, [4], by decide⟩
      | exact ⟨4, 3, [5, 1], by decide⟩
      | exact ⟨4, 2, [1, 2, 3], by decide⟩
      | exact ⟨4, 2, [1, 1, 1, 4], by decide⟩
      | exact ⟨4, 2, [2, 2, 4], by decide⟩
      | exact ⟨4, 3, [1, 2, 1, 1, 2], by decide⟩
      | exact ⟨4, 2, [1, 5, 1, 5], by decide⟩
      | exact ⟨4, 3, [1, 4, 1, 3, 2], by decide⟩
  · obtain ⟨a', e, rfl, he⟩ : ∃ a' e, a = 2 * a' + e ∧ e < 2 :=
      ⟨a / 2, a % 2, (Nat.div_add_mod a 2).symm, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨b', f, rfl, hf⟩ : ∃ b' f, b = 2 * b' + f ∧ f < 2 :=
      ⟨b / 2, b % 2, (Nat.div_add_mod b 2).symm, Nat.mod_lt _ (by norm_num)⟩
    have hr8 : 8 ≤ 2 ^ a' * 3 ^ b' := by
      rcases not_and_or.mp hab with h | h
      · have h1 : 2 ^ 3 ≤ 2 ^ a' := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 1 ≤ 3 ^ b' := Nat.one_le_pow _ _ (by norm_num)
        calc 8 = 2 ^ 3 * 1 := by norm_num
          _ ≤ 2 ^ a' * 3 ^ b' := Nat.mul_le_mul h1 h2
      · have h1 : 1 ≤ 2 ^ a' := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 3 ^ 2 ≤ 3 ^ b' := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 8 ≤ 1 * 3 ^ 2 := by norm_num
          _ ≤ 2 ^ a' * 3 ^ b' := Nat.mul_le_mul h1 h2
    have hr := ih (a' + b') (by omega) a' b' rfl hr8
    interval_cases e <;> interval_cases f
    · have h : 2 ^ (2 * a' + 0) * 3 ^ (2 * b' + 0) = (2 ^ a' * 3 ^ b') ^ 2 := by ring
      rw [h]
      exact strong_sq hF _ hr
    · have h : 2 ^ (2 * a' + 0) * 3 ^ (2 * b' + 1) = 3 * (2 ^ a' * 3 ^ b') ^ 2 := by ring
      rw [h]
      exact strong_mul hF 3 _ (by norm_num) (by norm_num) hr
    · have h : 2 ^ (2 * a' + 1) * 3 ^ (2 * b' + 0) = 2 * (2 ^ a' * 3 ^ b') ^ 2 := by ring
      rw [h]
      exact strong_mul hF 2 _ (by norm_num) (by norm_num) hr
    · have h : 2 ^ (2 * a' + 1) * 3 ^ (2 * b' + 1) = 6 * (2 ^ a' * 3 ^ b') ^ 2 := by ring
      rw [h]
      exact strong_mul hF 6 _ (by norm_num) (by norm_num) hr

/-- Every power `5 ^ c` with `c ≥ 1` has a strong word (`5 = K(2, 2)`, then fold with `x ∈ {1, 5}`). -/
private theorem strong_five
    (hF : ∀ (u : List ℕ) (c y : ℕ),
      ((u ++ [c + 1, y, 1, c] ++ u.reverse).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 =
        (y + 1) * ((u ++ [c + 1]).foldr (fun a p => (a * p.1 + p.2, p.1))
          ((1 : ℕ), (0 : ℕ))).1 ^ 2) :
    ∀ c : ℕ, 1 ≤ c →
    ∃ d e : ℕ, ∃ u : List ℕ, 2 ≤ d ∧ d ≤ 4 ∧ 2 ≤ e ∧ e ≤ 4 ∧ (∀ a ∈ u, 1 ≤ a ∧ a ≤ 5) ∧
      ((d :: u ++ [e]).foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 = 5 ^ c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro hc
  by_cases h1 : c = 1
  · subst h1
    exact ⟨2, 2, [], by decide⟩
  · obtain ⟨c', e, rfl, he⟩ : ∃ c' e, c = 2 * c' + e ∧ e < 2 :=
      ⟨c / 2, c % 2, (Nat.div_add_mod c 2).symm, Nat.mod_lt _ (by norm_num)⟩
    have hr := ih c' (by omega) (by omega)
    interval_cases e
    · have h : 5 ^ (2 * c' + 0) = (5 ^ c') ^ 2 := by ring
      rw [h]
      exact strong_sq hF _ hr
    · have h : 5 ^ (2 * c' + 1) = 5 * (5 ^ c') ^ 2 := by ring
      rw [h]
      exact strong_mul hF 5 _ (by norm_num) (by norm_num) hr

/-- The folding identity for continuants (the folding lemma for continued fractions, see van der
Poorten and Shallit, Folded continued fractions, J. Number Theory 40 (1992)): with `K(w) = (w.foldr step (1, 0)).1`,
`K(u ++ [c + 1, y, 1, c] ++ reverse u) = (y + 1) * K(u ++ [c + 1]) ^ 2`. -/
def H1 : Prop :=
  ∀ (u : List ℕ) (c y : ℕ),
    ((u ++ [c + 1, y, 1, c] ++ u.reverse).foldr (fun a p => (a * p.1 + p.2, p.1))
        ((1 : ℕ), (0 : ℕ))).1 =
      (y + 1) * ((u ++ [c + 1]).foldr (fun a p => (a * p.1 + p.2, p.1))
        ((1 : ℕ), (0 : ℕ))).1 ^ 2

/-- Zaremba's bound `5` for every `n ≥ 2` that is neither `3`-smooth nor a power of `5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (¬ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b) → (¬ ∃ c : ℕ, n = 5 ^ c) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5

-- `main`: the 3-smooth numbers and the powers of 5 are done above; H2 covers the rest.
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141822.main := by
  intro h1 h2 n hn
  by_cases h3 : ∃ a b : ℕ, n = 2 ^ a * 3 ^ b
  · obtain ⟨a, b, rfl⟩ := h3
    by_cases h8 : 8 ≤ 2 ^ a * 3 ^ b
    · exact zar_of_strong _ (strong_smooth h1 (a + b) a b rfl h8)
    · have ha : a ≤ 2 := by
        by_contra h
        have h1 : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
        have := Nat.mul_le_mul h1 h2
        omega
      have hb : b ≤ 1 := by
        by_contra h
        have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 3 ^ 2 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := Nat.mul_le_mul h1 h2
        omega
      interval_cases a <;> interval_cases b <;> (try norm_num at hn) <;> (try norm_num at h8) <;>
        first
        | exact zar_of_word [] 2 _ (by norm_num) (by norm_num) (by decide) (by decide)
        | exact zar_of_word [] 3 _ (by norm_num) (by norm_num) (by decide) (by decide)
        | exact zar_of_word [] 4 _ (by norm_num) (by norm_num) (by decide) (by decide)
        | exact zar_of_word [1] 5 _ (by norm_num) (by norm_num) (by decide) (by decide)
  · by_cases h5 : ∃ c : ℕ, n = 5 ^ c
    · obtain ⟨c, rfl⟩ := h5
      have hc : 1 ≤ c := by
        by_contra h
        have : c = 0 := by omega
        subst this
        norm_num at hn
      exact zar_of_strong _ (strong_five h1 c hc)
    · exact h2 n hn h3 h5

end OMA.R_oeis_a141822_R2
