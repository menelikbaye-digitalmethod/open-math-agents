import FormalConjectures.ErdosProblems.«364»

/-!
Reduction R3 of the strong gap conjecture for powerful numbers.

Triples outside the dyadic window c <= 2a, and triples in which two members share their
squarefree part, have a gap larger than the square root of a, unconditionally. Every member of a
triple is a square times the cube of its squarefree part. The finitely many small starts are
handled by shrinking the exponent, so no statement about consecutive triples is needed.
What remains is the eventual power gap for window triples with pairwise distinct squarefree
parts, split into the case where one member is a perfect square (H1) and the case where no
member is a perfect square (H2).

CREDIT: the glue from powerful triples to the nth-powerful statement is adapted from dk8827,
PR 4717 (reductions/Erdos364.erdos_364.variants.strong.R1.lean). The lemmas same_weight_gap and
root_lt_of_lt_pow are copied from Alewawa, PR 8658
(reductions/Erdos364.erdos_364.variants.strong.R1.H1.R1.lean). squarefree_part_dvd uses the
same factorization argument as cube_kernel by AlexTAC
(reductions/Erdos364.erdos_364.variants.strong.R1.H3.R1.H1.R1.H3.R1.lean).
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R3

open Nat

/-- Window triples with pairwise distinct squarefree parts, one member a perfect square. -/
def H1 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∃ N : ℕ,
    ∀ a b c s t u x y z : ℕ, N ≤ a → a < b → b < c → c ≤ 2 * a →
      a.Powerful → b.Powerful → c.Powerful →
      Squarefree s → Squarefree t → Squarefree u → s ≠ t → s ≠ u → t ≠ u →
      x ^ 2 * s = a → y ^ 2 * t = b → z ^ 2 * u = c →
      s ∣ x → t ∣ y → u ∣ z → (s = 1 ∨ t = 1 ∨ u = 1) →
      (a : ℝ) ^ e < (c : ℝ) - (a : ℝ)

/-- Window triples with pairwise distinct squarefree parts, no member a perfect square. -/
def H2 : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∃ N : ℕ,
    ∀ a b c s t u x y z : ℕ, N ≤ a → a < b → b < c → c ≤ 2 * a →
      a.Powerful → b.Powerful → c.Powerful →
      Squarefree s → Squarefree t → Squarefree u → s ≠ t → s ≠ u → t ≠ u →
      x ^ 2 * s = a → y ^ 2 * t = b → z ^ 2 * u = c →
      s ∣ x → t ∣ y → u ∣ z → 1 < s → 1 < t → 1 < u →
      (a : ℝ) ^ e < (c : ℝ) - (a : ℝ)

section Proof

private theorem infinitely_many_powerful : (Set.ofPred Powerful).Infinite := by
  have hSquare : ∀ n : ℕ, Powerful (n^2) := by
    intro n p hp
    obtain ⟨hPrime,hDvd,_⟩ := mem_primeFactors.mp hp
    change p^2 ∣ n^2
    have hd : p ∣ n := (hPrime.dvd_mul.mp (by simpa [pow_two] using hDvd)).elim id id
    simpa only [pow_two] using mul_dvd_mul hd hd
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => n^2) ?_).mono
  · rintro a ⟨n,rfl⟩
    exact hSquare n
  · intro a b h
    exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp h

private theorem below_power_of_two (N : ℕ) : N < 2^(N+1) := by
  induction N with
  | zero => decide
  | succ n ih =>
    rw [pow_succ (2 : ℕ) (n+1)]
    have hPos : 0 < (2 : ℕ)^(n+1) := by positivity
    omega

/-- Strict version of the small-start bound. -/
private theorem small_starts {a N : ℕ} {e : ℝ} (ha : a ≤ N) (he : 0 < e)
    (he' : e ≤ 1/((N : ℝ)+1)) : (a : ℝ)^e < 2 := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.zero_rpow he.ne']
    norm_num
  have hb : (a : ℝ) < (2 : ℝ)^(N+1) := by
    exact_mod_cast (Nat.lt_of_le_of_lt ha (below_power_of_two N))
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  calc
    (a : ℝ)^e < ((2 : ℝ)^(N+1))^e := Real.rpow_lt_rpow ha0 hb he
    _ = (2 : ℝ)^(((N : ℝ)+1)*e) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rfl
    _ ≤ 2 := by
      have h : ((N : ℝ)+1)*e ≤ 1 := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).mp he'
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h

private theorem same_weight_gap {m n s x y : ℕ}
    (hs : 0 < s) (hm : x ^ 2 * s = m) (hn : y ^ 2 * s = n) (hmn : m < n) :
    m < (n - m) ^ 2 := by
  have hxy : x < y := by
    by_contra! h
    have hmono : y ^ 2 * s ≤ x ^ 2 * s := by gcongr
    omega
  have hnext : (x + 1) ^ 2 * s ≤ n := by
    rw [← hn]
    gcongr
    omega
  have hsum : n - m + m = n := Nat.sub_add_cancel hmn.le
  have hxs : x * s < n - m := by
    nlinarith [Nat.zero_le (x * s)]
  have hsquare : s ≤ s ^ 2 := by
    nlinarith [Nat.one_le_iff_ne_zero.mpr hs.ne']
  calc
    m = x ^ 2 * s := hm.symm
    _ ≤ x ^ 2 * s ^ 2 := Nat.mul_le_mul_left _ hsquare
    _ = (x * s) ^ 2 := (mul_pow _ _ _).symm
    _ < (n - m) ^ 2 := by gcongr

private theorem root_lt_of_lt_pow {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    {j : ℕ} (hj : 0 < j) (h : a < d ^ j) : a ^ (1 / (j : ℝ)) < d := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  calc
    a ^ (1 / (j : ℝ)) < (d ^ j) ^ (1 / (j : ℝ)) :=
      Real.rpow_lt_rpow ha h (by positivity)
    _ = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd, mul_one_div,
        div_self hj'.ne', Real.rpow_one]

private theorem squarefree_part_dvd {n s x : ℕ} (hn : n.Powerful) (hn0 : 0 < n)
    (hs : Squarefree s) (h : x ^ 2 * s = n) : s ∣ x := by
  have hs0 : s ≠ 0 := hs.ne_zero
  have hx0 : x ≠ 0 := by
    intro hx
    simp [hx] at h
    omega
  have hfact : n.factorization = 2 • x.factorization + s.factorization := by
    rw [← h, Nat.factorization_mul (pow_ne_zero 2 hx0) hs0, Nat.factorization_pow]
  rw [← Nat.factorization_le_iff_dvd hs0 hx0, Finsupp.le_iff]
  intro p hp
  have hps : p ∈ s.primeFactors := Nat.support_factorization s ▸ hp
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hps
  have hpn : p ∣ n := h ▸ (hpd.mul_left (x^2))
  have h₂ := (Nat.Prime.pow_dvd_iff_le_factorization hpp hn0.ne').mp
    (hn p (Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn0.ne'⟩))
  have h₁ := (Nat.squarefree_iff_factorization_le_one hs0).mp hs p
  have he : n.factorization p = 2 * x.factorization p + s.factorization p := by
    simp [hfact, Finsupp.add_apply, two_smul, two_mul]
  omega


/-- From the window estimate for distinct squarefree parts: an eventual gap for all triples. -/
private theorem large_gap {e1 : ℝ} (he1 : 0 < e1) {N : ℕ}
    (h1 : ∀ a b c s t u x y z : ℕ, N ≤ a → a < b → b < c → c ≤ 2 * a →
      a.Powerful → b.Powerful → c.Powerful →
      Squarefree s → Squarefree t → Squarefree u → s ≠ t → s ≠ u → t ≠ u →
      x ^ 2 * s = a → y ^ 2 * t = b → z ^ 2 * u = c →
      s ∣ x → t ∣ y → u ∣ z → (a : ℝ)^e1 < (c : ℝ)-(a : ℝ)) :
    ∃ e : ℝ, 0 < e ∧ ∀ a b c : ℕ, N ≤ a → a < b → b < c →
      a.Powerful → b.Powerful → c.Powerful → (a : ℝ)^e < (c : ℝ)-(a : ℝ) := by
  let e : ℝ := min e1 (1 / ((2 : ℕ) : ℝ))
  have he : 0 < e := lt_min he1 (by positivity)
  refine ⟨e,he,?_⟩
  intro a b c hLarge hab hbc ha hb hc
  by_cases ha0 : a = 0
  · have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    rw [ha0, Nat.cast_zero, Real.zero_rpow he.ne', sub_zero]
    exact hc0
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hd : (0 : ℝ) ≤ (c : ℝ) - (a : ℝ) := by
    have hac : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show a ≤ c by omega)
    linarith
  have hHalf : (a : ℝ)^e ≤ (a : ℝ)^(1 / ((2 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (min_le_right _ _)
  have key : a < (c - a) ^ 2 → (a : ℝ)^e < (c : ℝ) - (a : ℝ) := by
    intro hlt
    have hcast : (a : ℝ) < ((c : ℝ) - (a : ℝ)) ^ 2 := by
      have h' : ((a : ℕ) : ℝ) < (((c - a : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hlt
      rwa [Nat.cast_sub (show a ≤ c by omega)] at h'
    exact hHalf.trans_lt (root_lt_of_lt_pow (by positivity) hd (by decide : 0 < 2) hcast)
  by_cases hwin : c ≤ 2 * a
  · obtain ⟨s,x,hx,hs⟩ := Nat.sq_mul_squarefree a
    obtain ⟨t,y,hy,ht⟩ := Nat.sq_mul_squarefree b
    obtain ⟨u,z,hz,hu⟩ := Nat.sq_mul_squarefree c
    have hs0 : 0 < s := Nat.pos_of_ne_zero hs.ne_zero
    have ht0 : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
    by_cases hst : s = t
    · rw [← hst] at hy
      have h2 := same_weight_gap hs0 hx hy hab
      exact key (h2.trans_le (Nat.pow_le_pow_left (show b - a ≤ c - a by omega) 2))
    by_cases hsu : s = u
    · rw [← hsu] at hz
      exact key (same_weight_gap hs0 hx hz (hab.trans hbc))
    by_cases htu : t = u
    · rw [← htu] at hz
      have h2 := same_weight_gap ht0 hy hz hbc
      exact key (hab.trans (h2.trans_le (Nat.pow_le_pow_left (show c - b ≤ c - a by omega) 2)))
    have hPow : (a : ℝ)^e ≤ (a : ℝ)^e1 :=
      Real.rpow_le_rpow_of_exponent_le ha1 (min_le_left _ _)
    exact hPow.trans_lt
      (h1 a b c s t u x y z hLarge hab hbc hwin ha hb hc hs ht hu hst hsu htu hx hy hz
        (squarefree_part_dvd ha (by omega) hs hx) (squarefree_part_dvd hb (by omega) ht hy)
        (squarefree_part_dvd hc (by omega) hu hz))
  · have hca : (a : ℝ) < (c : ℝ) - (a : ℝ) := by
      have h2 : ((2 * a : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast (show 2 * a < c by omega)
      push_cast at h2
      linarith
    have hOne : (a : ℝ)^e ≤ (a : ℝ)^(1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ha1 ((min_le_right _ _).trans (by norm_num))
    rw [Real.rpow_one] at hOne
    exact hOne.trans_lt hca

/-- Shrinking the exponent covers the finitely many small starts: their gap is at least 2. -/
private theorem all_gap {e1 : ℝ} (he1 : 0 < e1) {N : ℕ}
    (h1 : ∀ a b c : ℕ, N ≤ a → a < b → b < c →
      a.Powerful → b.Powerful → c.Powerful → (a : ℝ)^e1 < (c : ℝ)-(a : ℝ)) :
    ∃ e : ℝ, 0 < e ∧ ∀ a b c : ℕ, a < b → b < c →
      a.Powerful → b.Powerful → c.Powerful → (a : ℝ)^e < (c : ℝ)-(a : ℝ) := by
  let e : ℝ := min e1 (1/((N : ℝ)+1))
  have he : 0 < e := lt_min he1 (by positivity)
  refine ⟨e,he,?_⟩
  intro a b c hab hbc ha hb hc
  by_cases hLarge : N ≤ a
  · by_cases ha0 : a = 0
    · have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
      rw [ha0, Nat.cast_zero, Real.zero_rpow he.ne', sub_zero]
      exact hc0
    · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have hPow : (a : ℝ)^e ≤ (a : ℝ)^e1 :=
        Real.rpow_le_rpow_of_exponent_le ha1 (min_le_left _ _)
      exact hPow.trans_lt (h1 a b c hLarge hab hbc ha hb hc)
  · have hSpan : (a : ℝ)+2 ≤ c := by exact_mod_cast (show a + 2 ≤ c by omega)
    have := small_starts (a := a) (N := N) (by omega) he (min_le_right _ _)
    linarith

theorem main : H1 → H2 → type_of% @Erdos364.erdos_364.variants.strong := by
  rintro ⟨e1,he1,N1,h1⟩ ⟨e2,he2,N2,h2⟩
  let e0 : ℝ := min e1 e2
  have he0 : 0 < e0 := lt_min he1 he2
  obtain ⟨e3,he3,h3⟩ := large_gap he0 (N := max N1 N2) (by
    intro a b c s t u x y z hN hab hbc hwin ha hb hc hs ht hu hst hsu htu hx hy hz hsx hty huz
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    by_cases hsq : s = 1 ∨ t = 1 ∨ u = 1
    · exact (Real.rpow_le_rpow_of_exponent_le ha1 (min_le_left _ _)).trans_lt
        (h1 a b c s t u x y z (le_of_max_le_left hN) hab hbc hwin ha hb hc hs ht hu hst hsu htu
          hx hy hz hsx hty huz hsq)
    · have hs1 : 1 < s := by
        have := hs.ne_zero
        omega
      have ht1 : 1 < t := by
        have := ht.ne_zero
        omega
      have hu1 : 1 < u := by
        have := hu.ne_zero
        omega
      exact (Real.rpow_le_rpow_of_exponent_le ha1 (min_le_right _ _)).trans_lt
        (h2 a b c s t u x y z (le_of_max_le_right hN) hab hbc hwin ha hb hc hs ht hu hst hsu htu
          hx hy hz hsx hty huz hs1 ht1 hu1))
  obtain ⟨e,he,h⟩ := all_gap he3 h3
  refine ⟨e,he,fun k => ?_⟩
  exact h (nth Powerful k) (nth Powerful (k+1)) (nth Powerful (k+2))
    ((nth_lt_nth infinitely_many_powerful).mpr (by omega))
    ((nth_lt_nth infinitely_many_powerful).mpr (by omega))
    (nth_mem_of_infinite infinitely_many_powerful _)
    (nth_mem_of_infinite infinitely_many_powerful _)
    (nth_mem_of_infinite infinitely_many_powerful _)

end Proof

end OMA.R_Erdos364_erdos_364_variants_strong_R3
