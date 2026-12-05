import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R2 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2
-- Credit: @HaiTaoYan-NanKai

/-!
# A strict three-wave bound for Collatz cycles

A pair `(x,r)` records an initial odd value and the number of odd steps up to and
including the next descent. The final entry `(m,0)` marks the return to the minimum.
The product of the ordinary odd-step multipliers on one wave, divided by `3^r`, is
`1 + (1 - (2/3)^r)/x`. A wave of length two near the minimum is the only case that
needs a following wave. Consuming at most three consecutive waves gives a strict
upper bound for the product on every closed orbit with minimum at least 317.

At 645423 this bound puts the even-to-odd ratio strictly below 3647/2301.
Together with the inherited lower endpoint 1054/665 it forces at least 7667 steps.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R2

open CollatzConjecture

/-- Descent in the finite band below the new cutoff. The two filters select 2036 starts.
Enumerating these starts gives a latest first descent at step 287, from 626331. -/
def H1 : Prop :=
  ∀ n : ℕ, 600000 ≤ n → n < 645423 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239,
      251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543,
      559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839,
      859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 8192 ∉ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935,
      1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727,
      1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431,
      2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551,
      3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327,
      4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191,
      5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951,
      5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747,
      6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655,
      7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- The remaining periodic candidates obey the three-wave bound and both Farey barriers. -/
def H2 : Prop :=
  ∀ n k : ℕ, 645423 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239,
      251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543,
      559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839,
      859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 8192 ∉ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935,
      1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727,
      1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431,
      2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551,
      3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327,
      4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191,
      5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951,
      5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747,
      6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655,
      7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ) →
    7667 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2966 ≤ o → 4701 ≤ e →
    1054 * o < 665 * e → 2301 * e < 3647 * o →
    2 ^ e * (4 * n - 1) ^ o < (12 * n) ^ o →
    ∃ i : ℕ, collatzStep^[i] n < n

section ThreeWaves

-- A single odd step either begins or extends a wave.
private lemma wave_unit {n : ℕ} (hn : 0 < n) :
    (3 : ℚ) * n * (1 + (1 - (2 / 3 : ℚ) ^ 1) / n) = 3 * n + 1 := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn']
  ring

private lemma wave_grow_identity (r : ℕ) {n y : ℕ} (hn : 0 < n)
    (hy : 2 * y = 3 * n + 1) :
    (3 : ℚ) * n * (1 + (1 - (2 / 3 : ℚ) ^ (r + 1)) / n) =
      (3 * n + 1) * (1 + (1 - (2 / 3 : ℚ) ^ r) / y) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
  have heq : (2 : ℚ) * y = 3 * n + 1 := by exact_mod_cast hy
  calc
    _ = 3 * (n : ℚ) + 3 - 2 * (2 / 3 : ℚ) ^ r := by
      rw [pow_succ]
      field_simp [hn']
      ring
    _ = 2 * y + 2 * (1 - (2 / 3 : ℚ) ^ r) := by linarith only [heq]
    _ = _ := by
      rw [← heq]
      field_simp [hy']

private lemma wave_clear {m e o : ℕ} (hm : 317 ≤ m)
    (h : (2 : ℚ) ^ e < 3 ^ o * (1 + 1 / (4 * (m : ℚ) - 1)) ^ o) :
    2 ^ e * (4 * m - 1) ^ o < (12 * m) ^ o := by
  have hm' : (317 : ℚ) ≤ m := by exact_mod_cast hm
  have hd : 0 < 4 * (m : ℚ) - 1 := by linarith
  have hratio : (3 : ℚ) * (1 + 1 / (4 * (m : ℚ) - 1)) =
      12 * m / (4 * (m : ℚ) - 1) := by field_simp [hd.ne']; ring
  rw [← mul_pow, hratio, div_pow] at h
  have hh := (lt_div_iff₀ (pow_pos hd o)).mp h
  have hc : ((4 * m - 1 : ℕ) : ℚ) = 4 * m - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * m)]
    push_cast
    rfl
  rw [← hc] at hh
  exact_mod_cast hh

-- Adding an odd term at the front updates both the link equation and the product.
private lemma wave_link_merge {n y z r s : ℕ} (hy : 2*y = 3*n+1)
    (hz : 2^(r+s)*z+2^r = 3^r*(y+1)) :
    2^(r+1+s)*z+2^(r+1) = 3^(r+1)*(n+1) := by
  rw [show r+1+s = (r+s)+1 by omega, pow_succ, pow_succ, pow_succ]
  linear_combination 2 * hz + 3^r * hy

private lemma wave_prepend {m n t : ℕ} (F : ℕ → ℕ → ℚ) (ys : List (ℕ × ℕ))
    (hm : 0 < m) (hn : m ≤ n) (ht : 0 < t)
    (h : 3*n+1 = 2^t*(ys.headD (m,0)).1)
    (hb : ∀ p ∈ ys, m ≤ p.1 ∧ 0 < p.2)
    (hc : (ys ++ [(m,0)]).IsChain (fun (p q : ℕ × ℕ) =>
      ∃ s : ℕ, 1 ≤ s ∧ 2^(p.2+s)*q.1 + 2^p.2 = 3^p.2*(p.1+1)))
    (hunit : (3 : ℚ)*n*F 1 n = 3*(n : ℚ)+1)
    (hmerge : ∀ r y : ℕ, 2*y = 3*n+1 →
      (3 : ℚ)*n*F (r+1) n = (3*(n : ℚ)+1)*F r y) :
    ∃ zs : List (ℕ × ℕ), (zs.headD (m,0)).1 = n ∧
      (∀ p ∈ zs, m ≤ p.1 ∧ 0 < p.2) ∧
      (zs ++ [(m,0)]).IsChain (fun (p q : ℕ × ℕ) =>
        ∃ s : ℕ, 1 ≤ s ∧ 2^(p.2+s)*q.1 + 2^p.2 = 3^p.2*(p.1+1)) ∧
      (zs.map Prod.snd).sum = (ys.map Prod.snd).sum + 1 ∧
      (3 : ℚ)*n*(zs.map (fun p => F p.2 p.1)).prod =
        (3*(n : ℚ)+1)*(ys.map (fun p => F p.2 p.1)).prod := by
  let link (p q : ℕ × ℕ) := ∃ s : ℕ, 1 ≤ s ∧ 2^(p.2+s)*q.1+2^p.2 = 3^p.2*(p.1+1)
  change (ys ++ [(m,0)]).IsChain link at hc
  by_cases alone : 2 ≤ t
  · have first : link (n,1) (ys.headD (m,0)) := by
      refine ⟨t - 1, by omega, ?_⟩
      change 2^(1+(t-1))*(ys.headD (m,0)).1+2^1 = 3^1*(n+1)
      rw [show 1+(t-1) = t by omega, ← h]
      omega
    refine ⟨(n,1)::ys, rfl, ?_, ?_, by simp [Nat.add_comm], ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hn, Nat.zero_lt_one⟩
      · exact hb _ hp
    · cases ys with
      | nil => exact List.isChain_cons_cons.mpr ⟨first, hc⟩
      | cons p tail => exact List.isChain_cons_cons.mpr ⟨first, hc⟩
    · simpa only [List.map_cons, List.prod_cons, mul_assoc] using
        congrArg (fun a => a * (ys.map (fun p => F p.2 p.1)).prod) hunit
  · have ht1 : t = 1 := by omega
    subst t
    cases ys with
    | nil =>
      simp at h
      omega
    | cons p tail =>
      obtain ⟨y,r⟩ := p
      have hy : 2*y = 3*n+1 := by simpa using h.symm
      have grow (q : ℕ × ℕ) (e : link (y,r) q) : link (n,r+1) q := by
        obtain ⟨s, hs, eq⟩ := e
        exact ⟨s, hs, wave_link_merge hy eq⟩
      refine ⟨(n,r+1)::tail, rfl, ?_, ?_, by simp [Nat.add_right_comm], ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hn, Nat.succ_pos _⟩
        · exact hb _ (List.mem_cons_of_mem _ hq)
      · change ((y,r)::(tail ++ [(m,0)])).IsChain link at hc
        change ((n,r+1)::(tail ++ [(m,0)])).IsChain link
        generalize tail ++ [(m,0)] = rest at hc ⊢
        cases rest with
        | nil => simp
        | cons q rest =>
          exact List.isChain_cons_cons.mpr
            ⟨grow q (List.isChain_cons_cons.mp hc).1, (List.isChain_cons_cons.mp hc).2⟩
      · simpa only [List.map_cons, List.prod_cons, mul_assoc] using
          congrArg (fun a => a * (tail.map (fun p => F p.2 p.1)).prod) (hmerge r y hy)

-- Read ordinary steps backwards from the return and count every halving and odd step.
private lemma wave_extract (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else 3*n+1)
    (C : ℕ → ℕ → ℕ → ℕ) (hzero : ∀ n p, C 0 n p = 0)
    (hstep : ∀ k n p, C (k+1) n p = (if n%2=p then 1 else 0) + C k (T n) p)
    {m : ℕ} (hm : 0 < m) (hmOdd : m%2 = 1)
    (k n : ℕ) (hend : T^[k] n = m) (hmin : ∀ i ≤ k, m ≤ T^[i] n) :
    ∃ (t : ℕ) (xs : List (ℕ × ℕ)),
      n = 2^t*(xs.headD (m,0)).1 ∧ (xs.headD (m,0)).1 % 2 = 1 ∧
      (∀ p ∈ xs, m ≤ p.1 ∧ 0 < p.2) ∧
      (xs ++ [(m,0)]).IsChain (fun (p q : ℕ × ℕ) =>
        ∃ s : ℕ, 1 ≤ s ∧ 2^(p.2+s)*q.1 + 2^p.2 = 3^p.2*(p.1+1)) ∧
      (xs.map Prod.snd).sum = C k n 1 ∧
      (2:ℚ)^(C k n 0) * m = (n:ℚ)*3^(C k n 1)*(xs.map (fun p => (1 + (1 - (2/3 : ℚ)^p.2) / p.1))).prod := by
  induction k generalizing n with
  | zero =>
    have hnm : n = m := by simpa using hend
    subst n
    exact ⟨0, [], by simp, by simpa, by simp, by simp, by simp [hzero], by simp [hzero]⟩
  | succ k ih =>
    have hn : m ≤ n := by simpa using hmin 0 (Nat.zero_le _)
    have hlast : T^[k] (T n) = m := by simpa only [Function.iterate_succ_apply] using hend
    have hlower (i : ℕ) (hi : i ≤ k) : m ≤ T^[i] (T n) := by
      simpa only [Function.iterate_succ_apply] using hmin (i+1) (by omega)
    obtain ⟨t, ys, hhead, hodd, hb, hc, hlen, hprod⟩ := ih (T n) hlast hlower
    by_cases he : n % 2 = 0
    · have hn2 : n = 2 * T n := by rw [hT, if_pos he]; omega
      have hrat : (n : ℚ) = 2*(T n : ℚ) := by exact_mod_cast hn2
      have c0 : C (k+1) n 0 = C k (T n) 0 + 1 := by simp [hstep, he, Nat.add_comm]
      have c1 : C (k+1) n 1 = C k (T n) 1 := by simp [hstep, he]
      refine ⟨t+1, ys, ?_, hodd, hb, hc, hlen.trans c1.symm, ?_⟩
      · calc n = 2*(T n) := hn2
          _ = 2^(t+1)*(ys.headD (m,0)).1 := by rw [hhead, pow_succ']; ring
      · rw [c0, c1, pow_succ', mul_assoc, hprod, hrat]
        ring
    · have ho : n%2 = 1 := by omega
      have hTn : T n = 3*n+1 := by simp [hT, he]
      have hnat : 3*n+1 = 2^t*(ys.headD (m,0)).1 := hTn.symm.trans hhead
      have ht : 0 < t := by
        by_contra h
        have : t = 0 := by omega
        simp only [this, pow_zero, one_mul] at hnat
        omega
      obtain ⟨zs, hz, hzb, hzc, hzl, hzp⟩ :=
        wave_prepend (fun r x => 1 + (1 - (2/3:ℚ)^r) / x) ys hm hn ht hnat hb hc
          (wave_unit (hm.trans_le hn)) (fun r y hy => wave_grow_identity r (hm.trans_le hn) hy)
      have c0 : C (k+1) n 0 = C k (T n) 0 := by simp [hstep, ho]
      have c1 : C (k+1) n 1 = C k (T n) 1 + 1 := by simp [hstep, ho, Nat.add_comm]
      refine ⟨0, zs, by simpa using hz.symm, by simpa only [hz] using ho, hzb, hzc, ?_, ?_⟩
      · rw [hzl, hlen, c1]
      · rw [c0, c1, hprod, pow_succ, hTn]
        push_cast
        linear_combination - (3:ℚ)^(C k (3*n+1) 1) * hzp

/-- After a one-term wave, at least two halvings are needed to reach the next start. -/
private lemma wave_single_descent {m x : ℕ} (tail : List (ℕ × ℕ))
    (bounds : ∀ p ∈ tail, m ≤ p.1)
    (chain : (((x, 1) :: tail) ++ [(m, 0)]).IsChain (fun (p q : ℕ × ℕ) =>
      ∃ s : ℕ, 1 ≤ s ∧ 2 ^ (p.2 + s) * q.1 + 2 ^ p.2 = 3 ^ p.2 * (p.1 + 1))) :
    4 * m ≤ 3 * x + 1 := by
  have first : ∃ y, m ≤ y ∧ ∃ s : ℕ, 1 ≤ s ∧ 2 ^ (1 + s) * y + 2 = 3 * (x + 1) := by
    cases tail with
    | nil => exact ⟨m, le_rfl, by simpa using (List.isChain_cons_cons.mp chain).1⟩
    | cons p t => exact ⟨p.1, bounds p (by simp), by simpa using (List.isChain_cons_cons.mp chain).1⟩
  obtain ⟨y, hy, s, hs, he⟩ := first
  have hp : 2 ^ 2 ≤ (2 : ℕ) ^ (1 + s) := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul hp hy
  omega

-- At the minimum, a wave of length one would give 4m ≤ 3m+1.
private lemma wave_head_min {m t : ℕ} {xs : List (ℕ × ℕ)}
    (h : m = 2^t*(xs.headD (m,0)).1)
    (hb : ∀ p ∈ xs, m ≤ p.1 ∧ 0 < p.2) : (xs.headD (m,0)).1 = m := by
  cases xs with
  | nil => rfl
  | cons p ps =>
    change m = 2^t*p.1 at h
    change p.1 = m
    apply le_antisymm _ (hb p (by simp)).1
    calc p.1 = 1 * p.1 := by simp
      _ ≤ 2^t * p.1 := Nat.mul_le_mul_right _ (Nat.one_le_pow t 2 (by decide))
      _ = m := h.symm

private lemma wave_min_long {m : ℕ} {xs : List (ℕ × ℕ)}
    (hm : 317 ≤ m) (hne : xs ≠ []) (hh : (xs.headD (m,0)).1 = m)
    (hb : ∀ p ∈ xs, m ≤ p.1 ∧ 0 < p.2)
    (hc : (xs ++ [(m,0)]).IsChain (fun (p q : ℕ × ℕ) =>
      ∃ s : ℕ, 1 ≤ s ∧ 2^(p.2+s)*q.1 + 2^p.2 = 3^p.2*(p.1+1))) :
    ∃ p ∈ xs, 2 ≤ p.2 := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons p tail =>
    obtain ⟨x,r⟩ := p
    change x = m at hh
    subst x
    refine ⟨(m,r), by simp, ?_⟩
    change 2 ≤ r
    have hr : 0 < r := (hb (m,r) (by simp)).2
    by_contra hshort
    have : r = 1 := by omega
    subst r
    have := wave_single_descent tail (fun p hp => (hb p (List.mem_cons_of_mem _ hp)).1) hc
    omega

-- Greedily group waves from the front. The final sentinel prevents wraparound.
private lemma wave_forced_link {m x y : ℕ} (hy : m ≤ y) (hs : 9*x+5 < 16*m)
    (h : ∃ s : ℕ, 1 ≤ s ∧ 2^(2+s)*y + 2^2 = 3^2*(x+1)) :
    8*y = 9*x+5 := by
  obtain ⟨s, hs1, he⟩ := h
  have hs2 : s = 1 := by
    by_contra hn
    have hp : 2^4 ≤ (2:ℕ)^(2+s) := Nat.pow_le_pow_right (by decide) (by omega)
    have hl := Nat.mul_le_mul hp hy
    norm_num at he hl
    omega
  subst s
  norm_num at he
  omega

private lemma wave_pack_core {m : ℕ} (hm : 317 ≤ m)
    (F : ℕ → ℕ → ℚ) (W : ℚ) (hW : 0 < W) (hF : ∀ r x, 0 < F r x)
    (h1 : ∀ x, m ≤ x → 4*m ≤ 3*x+1 → F 1 x ≤ W)
    (h2 : ∀ x, m ≤ x → 10*m ≤ 9*x → F 2 x < W^2)
    (h3 : ∀ x r, m ≤ x → 3 ≤ r → F r x < W^r)
    (h22 : ∀ x y, m ≤ x → 8*y = 9*x+5 → 85*m ≤ 81*x → F 2 x * F 2 y < W^4)
    (h2r : ∀ x y r, m ≤ x → 8*y = 9*x+5 → 3 ≤ r → F 2 x * F r y < W^(2+r))
    (h22r : ∀ x y z r, m ≤ x → 8*y = 9*x+5 → 8*z = 9*y+5 → 2 ≤ r →
      F 2 x * F 2 y * F r z < W^(4+r))
    (xs : List (ℕ × ℕ))
    (hb : ∀ p ∈ xs, m ≤ p.1 ∧ 0 < p.2)
    (hc : (xs ++ [(m,0)]).IsChain (fun (p q : ℕ × ℕ) =>
      ∃ s : ℕ, 1 ≤ s ∧ 2^(p.2+s) * q.1 + 2^p.2 = 3^p.2*(p.1+1))) :
    (xs.map (fun p => F p.2 p.1)).prod ≤ W^(xs.map Prod.snd).sum ∧
    ((∃ p ∈ xs, 2 ≤ p.2) →
      (xs.map (fun p => F p.2 p.1)).prod < W^(xs.map Prod.snd).sum) := by
  let link (p q : ℕ × ℕ) := ∃ s : ℕ, 1 ≤ s ∧ 2^(p.2+s)*q.1 + 2^p.2 = 3^p.2*(p.1+1)
  let wt (p : ℕ × ℕ) := F p.2 p.1
  let eligible (p : ℕ × ℕ) := m ≤ p.1 ∧ 0 < p.2
  change (xs ++ [(m,0)]).IsChain link at hc
  change ∀ p ∈ xs, eligible p at hb
  have next_one (x : ℕ) (tail : List (ℕ × ℕ))
      (bounds : ∀ p ∈ tail, eligible p)
      (chain : (((x,1)::tail) ++ [(m,0)]).IsChain link) : 4*m ≤ 3*x+1 := by
    exact wave_single_descent tail (fun p hp => (bounds p hp).1) chain
  have packet (x r : ℕ) (tail : List (ℕ × ℕ))
      (hx : m ≤ x) (hr : 0 < r) (bounds : ∀ p ∈ tail, eligible p)
      (chain : (((x,r)::tail) ++ [(m,0)]).IsChain link) :
      ∃ block rest : List (ℕ × ℕ), (x,r)::tail = block ++ rest ∧ block ≠ [] ∧
        ((block.map wt).prod < W^(block.map Prod.snd).sum ∨
          (block = [(x,1)] ∧ F 1 x ≤ W)) := by
    by_cases hsingle : r = 1
    · subst r
      exact ⟨[(x,1)], tail, rfl, by simp, Or.inr ⟨rfl, h1 x hx (next_one x tail bounds chain)⟩⟩
    by_cases htwo : r = 2
    · subst r
      by_cases good : 10*m ≤ 9*x
      · exact ⟨[(x,2)], tail, rfl, by simp, Or.inl (by simpa [wt] using h2 x hx good)⟩
      have small : 9*x+5 < 16*m := by omega
      cases tail with
      | nil =>
        have he := wave_forced_link (y := m) le_rfl small (List.isChain_cons_cons.mp chain).1
        omega
      | cons q tail =>
        obtain ⟨y,t⟩ := q
        have hy := bounds (y,t) (by simp)
        change m ≤ y ∧ 0 < t at hy
        have c := List.isChain_cons_cons.mp chain
        have hxy := wave_forced_link hy.1 small c.1
        have bt : ∀ p ∈ tail, eligible p := fun p hp => bounds p (List.mem_cons_of_mem _ hp)
        have ht : 2 ≤ t := by
          by_contra hf
          have ht1 : t = 1 := by omega
          subst t
          have := next_one y tail bt c.2
          omega
        by_cases ht2 : t = 2
        · subst t
          by_cases goodPair : 85*m ≤ 81*x
          · exact ⟨[(x,2),(y,2)], tail, rfl, by simp,
              Or.inl (by simpa [wt] using h22 x y hx hxy goodPair)⟩
          have smallY : 9*y+5 < 16*m := by omega
          cases tail with
          | nil =>
            have he := wave_forced_link (y := m) le_rfl smallY (List.isChain_cons_cons.mp c.2).1
            omega
          | cons q rest =>
            obtain ⟨z,u⟩ := q
            have hz := bt (z,u) (by simp)
            change m ≤ z ∧ 0 < u at hz
            have c' := List.isChain_cons_cons.mp c.2
            have hyz := wave_forced_link hz.1 smallY c'.1
            have hu : 2 ≤ u := by
              by_contra hf
              have hu1 : u = 1 := by omega
              subst u
              have := next_one z rest (fun p hp => bt p (List.mem_cons_of_mem _ hp)) c'.2
              omega
            exact ⟨[(x,2),(y,2),(z,u)], rest, rfl, by simp,
              Or.inl (by simpa [wt, mul_assoc, ← Nat.add_assoc] using h22r x y z u hx hxy hyz hu)⟩
        · exact ⟨[(x,2),(y,t)], tail, rfl, by simp,
            Or.inl (by simpa [wt] using h2r x y t hx hxy (by omega))⟩
    · exact ⟨[(x,r)], tail, rfl, by simp, Or.inl (by simpa [wt] using h3 x r hx (by omega))⟩
  have go (k : ℕ) : ∀ l : List (ℕ × ℕ), l.length = k → (∀ p ∈ l, eligible p) →
      (l ++ [(m,0)]).IsChain link →
      (l.map wt).prod ≤ W^(l.map Prod.snd).sum ∧
      ((∃ p ∈ l, 2 ≤ p.2) → (l.map wt).prod < W^(l.map Prod.snd).sum) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro l hk bounds chain
      cases l with
      | nil => simp
      | cons p tail =>
        obtain ⟨x,r⟩ := p
        have hp := bounds (x,r) (by simp)
        obtain ⟨block, rest, heq, hne, hgain⟩ := packet x r tail hp.1 hp.2
          (fun p hp => bounds p (List.mem_cons_of_mem _ hp)) chain
        rw [heq] at hk bounds chain ⊢
        have hlen : rest.length < k := by
          rw [List.length_append] at hk
          have := List.length_pos_iff.mpr hne
          omega
        have hrest := ih rest.length hlen rest rfl (fun p hp => bounds p (List.mem_append_right _ hp))
          (by rw [List.append_assoc] at chain; exact chain.right_of_append)
        rw [List.map_append, List.prod_append, List.map_append, List.sum_append, pow_add]
        have positive : 0 < (block.map wt).prod := by
          apply List.prod_pos
          intro a ha
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
          exact hF _ _
        rcases hgain with hlt | ⟨rfl, hw⟩
        · have hstrong := (mul_le_mul_of_nonneg_left hrest.1 positive.le).trans_lt
            (mul_lt_mul_of_pos_right hlt (pow_pos hW _))
          exact ⟨hstrong.le, fun _ => hstrong⟩
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            List.sum_cons, List.sum_nil, add_zero, pow_one] at positive ⊢
          change 0 < F 1 x at positive
          constructor
          · exact (mul_le_mul_of_nonneg_left hrest.1 positive.le).trans
              (mul_le_mul_of_nonneg_right hw (pow_pos hW _).le)
          · rintro ⟨p, hp, hp2⟩
            have hp' : p ∈ rest := by
              rcases List.mem_cons.mp hp with he | he
              · subst p
                norm_num at hp2
              · exact he
            exact (mul_lt_mul_of_pos_left (hrest.2 ⟨p,hp',hp2⟩) positive).trans_le
              (mul_le_mul_of_nonneg_right hw (pow_pos hW _).le)
  exact go _ xs rfl hb hc

private lemma wave_packet_bound {m : ℕ} (hm : 317 ≤ m) (xs : List (ℕ × ℕ))
    (hb : ∀ p ∈ xs, m ≤ p.1 ∧ 0 < p.2)
    (hc : (xs ++ [(m,0)]).IsChain (fun (p q : ℕ × ℕ) =>
      ∃ s : ℕ, 1 ≤ s ∧ 2^(p.2+s) * q.1 + 2^p.2 = 3^p.2*(p.1+1))) :
    (∃ p ∈ xs, 2 ≤ p.2) →
      (xs.map (fun p => 1 + (1 - (2 / 3 : ℚ)^p.2) / p.1)).prod <
        (1 + 1 / (4 * (m : ℚ) - 1))^(xs.map Prod.snd).sum := by
  let waveFactor (r x : ℕ) : ℚ := 1 + (1 - (2 / 3 : ℚ) ^ r) / x
  let waveTick (m : ℕ) : ℚ := 1 / (4 * (m : ℚ) - 1)
  let waveTarget (m : ℕ) : ℚ := 1 + waveTick m

  have wave_tick_pos {m : ℕ} (hm : 317 ≤ m) : 0 < waveTick m := by
    have h : (317 : ℚ) ≤ m := by exact_mod_cast hm
    exact one_div_pos.mpr (by linarith)

  have wave_one_le (r x : ℕ) : 1 ≤ waveFactor r x := by
    have h : (2 / 3 : ℚ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg x))

  have wave_linear_bound {m x r : ℕ} {a : ℚ} (hm : 317 ≤ m) (hx : 0 < x)
      (h : (1 - (2 / 3 : ℚ) ^ r) * (4 * (m : ℚ)) ≤ a * x) :
      waveFactor r x ≤ 1 + a * waveTick m := by
    have hd : 0 < 4 * (m : ℚ) - 1 := one_div_pos.mp (wave_tick_pos hm)
    have hc : (2 / 3 : ℚ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [waveFactor, waveTick]
    rw [mul_one_div]
    exact add_le_add le_rfl ((div_le_div_iff₀ (by exact_mod_cast hx) hd).2 (by linarith))

  -- Extend an estimate for the shortest packet to longer runs.
  have wave_grow {m x r : ℕ} (hm : 317 ≤ m) (hx : m ≤ x) (hr : 2 ≤ r) :
      waveFactor (r + 1) x ≤ waveFactor r x * waveTarget m := by
    have hm' : (317 : ℚ) ≤ m := by exact_mod_cast hm
    have hx' : (m : ℚ) ≤ x := by exact_mod_cast hx
    have ht := wave_tick_pos hm
    have hp : (2 / 3 : ℚ) ^ r ≤ 3 / 4 := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [pow_add]
      have h : (2 / 3 : ℚ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      norm_num
      linarith
    have inc : (((2 / 3 : ℚ) ^ r / 3) / x) ≤ waveTick m := by
      dsimp only [waveTick]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      have h := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℚ) m)
      have h' : 0 ≤ (2 / 3 : ℚ) ^ r := by positivity
      nlinarith
    calc
      waveFactor (r + 1) x = waveFactor r x + ((2 / 3 : ℚ) ^ r / 3) / x := by
        dsimp only [waveFactor]
        rw [pow_succ]
        ring
      _ ≤ waveFactor r x + waveTick m := by linarith
      _ ≤ waveFactor r x * waveTarget m := by
        dsimp only [waveTarget]
        nlinarith [mul_le_mul_of_nonneg_right (wave_one_le r x) ht.le]

  have wave_extend {m x r b d : ℕ} {A : ℚ} (hm : 317 ≤ m) (hx : m ≤ x)
      (ha : 0 ≤ A) (hb : 2 ≤ b) (hr : b ≤ r)
      (base : A * waveFactor b x < waveTarget m ^ (d + b)) :
      A * waveFactor r x < waveTarget m ^ (d + r) := by
    have ht : 0 < waveTarget m := by
      dsimp only [waveTarget]
      linarith [wave_tick_pos hm]
    induction r, hr using Nat.le_induction with
    | base => exact base
    | succ r hr ih =>
      calc
        A * waveFactor (r + 1) x ≤ A * (waveFactor r x * waveTarget m) :=
          mul_le_mul_of_nonneg_left (wave_grow hm hx (hb.trans hr)) ha
        _ = (A * waveFactor r x) * waveTarget m := by ring
        _ < waveTarget m ^ (d + (r + 1)) := by
          rw [← Nat.add_assoc, pow_succ]
          exact mul_lt_mul_of_pos_right ih ht

  -- Single blocks with enough descent.
  have wave_single_one {m x : ℕ} (hm : 317 ≤ m) (hx : m ≤ x)
      (hy : 4 * m ≤ 3 * x + 1) : waveFactor 1 x ≤ waveTarget m := by
    have hy' : 4 * (m : ℚ) ≤ 3 * x + 1 := by exact_mod_cast hy
    have hx' : 0 < (x : ℚ) := by exact_mod_cast (show 0 < x by omega)
    have hd : 0 < 4 * (m : ℚ) - 1 := one_div_pos.mp (wave_tick_pos hm)
    dsimp only [waveFactor, waveTarget, waveTick]
    apply add_le_add le_rfl
    exact (div_le_div_iff₀ hx' hd).2 (by norm_num; linarith)

  have wave_single_two {m x : ℕ} (hm : 317 ≤ m) (hx : m ≤ x)
      (h : 10 * m ≤ 9 * x) : waveFactor 2 x < waveTarget m ^ 2 := by
    have h' : 10 * (m : ℚ) ≤ 9 * x := by exact_mod_cast h
    have ht := wave_tick_pos hm
    refine (wave_linear_bound (a := 2) hm (by omega) (by norm_num; linarith)).trans_lt ?_
    dsimp only [waveTarget]
    nlinarith [mul_pos ht ht]

  have wave_single_long {m x r : ℕ} (hm : 317 ≤ m) (hx : m ≤ x) (hr : 3 ≤ r) :
      waveFactor r x < waveTarget m ^ r := by
    have hx' : (m : ℚ) ≤ x := by exact_mod_cast hx
    have ht := wave_tick_pos hm
    have base : waveFactor 3 x < waveTarget m ^ 3 := by
      refine (wave_linear_bound (a := 76/27) hm (by omega) (by norm_num; linarith)).trans_lt ?_
      dsimp only [waveTarget]
      apply sub_pos.mp
      ring_nf
      positivity
    simpa using wave_extend (A := 1) (d := 0) hm hx (by norm_num) (by decide : 2 ≤ 3)
      hr (by simpa using base)

  -- A short block with insufficient descent draws on its next one or two blocks.
  have wave_pair_two {m x y : ℕ} (hm : 317 ≤ m) (hx : m ≤ x)
      (hy : 8 * y = 9 * x + 5) (h : 85 * m ≤ 81 * x) :
      waveFactor 2 x * waveFactor 2 y < waveTarget m ^ 4 := by
    have hy' : 8 * (y : ℚ) = 9 * x + 5 := by exact_mod_cast hy
    have h' : 85 * (m : ℚ) ≤ 81 * x := by exact_mod_cast h
    have ht := wave_tick_pos hm
    have a := wave_linear_bound (x := x) (r := 2) (a := 36/17) hm (by omega) (by norm_num; linarith)
    have b := wave_linear_bound (x := y) (r := 2) (a := 32/17) hm (by omega) (by norm_num; linarith)
    refine (mul_le_mul a b (le_trans (by norm_num) (wave_one_le 2 y)) (by positivity)).trans_lt ?_
    dsimp only [waveTarget]
    apply sub_pos.mp
    ring_nf
    positivity

  have wave_pair_long {m x y r : ℕ} (hm : 317 ≤ m) (hx : m ≤ x)
      (hy : 8 * y = 9 * x + 5) (hr : 3 ≤ r) :
      waveFactor 2 x * waveFactor r y < waveTarget m ^ (2 + r) := by
    have hx' : (m : ℚ) ≤ x := by exact_mod_cast hx
    have hy' : 8 * (y : ℚ) = 9 * x + 5 := by exact_mod_cast hy
    have ht := wave_tick_pos hm
    have a := wave_linear_bound (x := x) (r := 2) (a := 20/9) hm (by omega) (by norm_num; linarith)
    have b := wave_linear_bound (x := y) (r := 3) (a := 608/243) hm (by omega) (by norm_num; linarith)
    apply wave_extend hm (by omega) (le_trans (by norm_num) (wave_one_le 2 x)) (by decide) hr
    refine (mul_le_mul a b (le_trans (by norm_num) (wave_one_le 3 y)) (by positivity)).trans_lt ?_
    dsimp only [waveTarget]
    apply sub_pos.mp
    ring_nf
    positivity

  have wave_triple {m x y z r : ℕ} (hm : 317 ≤ m) (hx : m ≤ x)
      (hy : 8 * y = 9 * x + 5) (hz : 8 * z = 9 * y + 5) (hr : 2 ≤ r) :
      waveFactor 2 x * waveFactor 2 y * waveFactor r z < waveTarget m ^ (4 + r) := by
    have hx' : (m : ℚ) ≤ x := by exact_mod_cast hx
    have hy' : 8 * (y : ℚ) = 9 * x + 5 := by exact_mod_cast hy
    have hz' : 8 * (z : ℚ) = 9 * y + 5 := by exact_mod_cast hz
    have ht := wave_tick_pos hm
    have a := wave_linear_bound (x := x) (r := 2) (a := 20/9) hm (by omega) (by norm_num; linarith)
    have b := wave_linear_bound (x := y) (r := 2) (a := 160/81) hm (by omega) (by norm_num; linarith)
    have c := wave_linear_bound (x := z) (r := 2) (a := 1280/729) hm (by omega) (by norm_num; linarith)
    have hab := mul_le_mul a b (le_trans (by norm_num) (wave_one_le 2 y)) (by positivity)
    apply wave_extend hm (by omega)
      (mul_nonneg (le_trans (by norm_num) (wave_one_le 2 x)) (le_trans (by norm_num) (wave_one_le 2 y)))
      (by decide) hr
    refine (mul_le_mul hab c (le_trans (by norm_num) (wave_one_le 2 z)) (by positivity)).trans_lt ?_
    dsimp only [waveTarget]
    apply sub_pos.mp
    ring_nf
    positivity

  have hw : 0 < waveTarget m := by
    dsimp only [waveTarget]
    linarith [wave_tick_pos hm]
  exact (wave_pack_core hm waveFactor (waveTarget m) hw
    (fun r x => lt_of_lt_of_le zero_lt_one (wave_one_le r x))
    (fun _ => wave_single_one hm) (fun _ => wave_single_two hm)
    (fun _ _ => wave_single_long hm) (fun _ _ => wave_pair_two hm)
    (fun _ _ _ => wave_pair_long hm) (fun _ _ _ _ => wave_triple hm) xs hb hc).2

-- Cancel the common minimum in the product identity for the closed orbit.
private lemma wave_cycle_bound (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else 3*n+1)
    (C : ℕ → ℕ → ℕ → ℕ) (hzero : ∀ n p, C 0 n p = 0)
    (hstep : ∀ k n p, C (k+1) n p = (if n%2=p then 1 else 0) + C k (T n) p)
    {m k : ℕ} (hm : 317 ≤ m) (hmOdd : m % 2 = 1) (ho : 0 < C k m 1)
    (hend : T^[k] m = m) (hmin : ∀ i ≤ k, m ≤ T^[i] m) :
    2 ^ (C k m 0) * (4*m-1) ^ (C k m 1) < (12*m) ^ (C k m 1) := by
  let F (r x : ℕ) : ℚ := 1 + (1 - (2 / 3 : ℚ)^r) / x
  have hm' : 0 < m := by omega
  obtain ⟨t, xs, head, _, bounds, chain, count, product⟩ :=
    wave_extract T hT C hzero hstep hm' hmOdd k m hend hmin
  have nonempty : xs ≠ [] := by
    rintro rfl
    simp at count
    omega
  have long := wave_min_long hm nonempty (wave_head_min head bounds) bounds chain
  have strict := wave_packet_bound hm xs bounds chain long
  rw [count] at strict
  have hmrat : 0 < (m : ℚ) := by exact_mod_cast hm'
  have identity : (2 : ℚ)^(C k m 0) =
      3^(C k m 1) * (xs.map (fun p => F p.2 p.1)).prod := by
    apply mul_right_cancel₀ hmrat.ne'
    linear_combination product
  apply wave_clear hm
  rw [identity]
  exact mul_lt_mul_of_pos_left strict (by positivity)

private lemma wave_count_succ (T : ℕ → ℕ) (k n p : ℕ) :
    ((Finset.range (k + 1)).filter (fun i => T^[i] n % 2 = p)).card =
      (if n % 2 = p then 1 else 0) +
        ((Finset.range k).filter (fun i => T^[i] (T n) % 2 = p)).card := by
  have count (l a : ℕ) : ((Finset.range l).filter (fun i => T^[i] a % 2 = p)).card =
      ∑ i ∈ Finset.range l, if T^[i] a % 2 = p then 1 else 0 :=
    Finset.natCast_card_filter (R := ℕ) _ _
  rw [count, count, Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, add_comm]
  congr 1

/-- On a positive return to its minimum, the ordinary even and odd step counts
obey the strict three-wave bound. A return need not be the first return. -/
theorem three_wave_cycle {m k : ℕ} (hm : 317 ≤ m) (hk : 0 < k)
    (hret : collatzStep^[k] m = m) (hmin : ∀ i ≤ k, m ≤ collatzStep^[i] m) :
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] m % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] m % 2 = 1)).card
    2 ^ e * (4 * m - 1) ^ o < (12 * m) ^ o := by
  let C (l n p : ℕ) := ((Finset.range l).filter (fun i => collatzStep^[i] n % 2 = p)).card
  have stepEq (n : ℕ) : collatzStep n = if n % 2 = 0 then n / 2 else 3 * n + 1 := by
    simp only [collatzStep, Nat.even_iff]
  have hodd : m % 2 = 1 := by
    by_contra h
    have he : m % 2 = 0 := by omega
    have hfirst : m ≤ collatzStep m := by simpa using hmin 1 hk
    rw [stepEq, if_pos he] at hfirst
    omega
  have hcount : 0 < C k m 1 :=
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2.odd_card_pos hk hodd
  exact wave_cycle_bound collatzStep stepEq C (by simp [C]) (wave_count_succ collatzStep)
    hm hodd hcount hret hmin

-- A cubic lower bound for (1-x)^k keeps the cutoff certificate small.
private lemma cubic_lower (k : ℕ) (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 - k * x + k * ((k : ℚ) - 1) * x ^ 2 / 2 -
        k * ((k : ℚ) - 1) * ((k : ℚ) - 2) * x ^ 3 / 6 ≤ (1 - x) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprod : 0 ≤ (k : ℚ) * (k - 1 : ℚ) * (k - 2 : ℚ) := by
      by_cases hk : 2 ≤ k
      · have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
        exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
      · have : k ≤ 1 := by omega
        interval_cases k <;> norm_num
    rw [pow_succ (1 - x)]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx'),
      mul_nonneg hprod (pow_nonneg hx 4)]

private lemma cutoff_power :
    ((3 : ℚ) / (1 - 1 / 2581692)) ^ 2301 ≤ 2 ^ 3647 := by
  rw [div_pow, div_le_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 1 - 1 / 2581692) _)]
  have hc := cubic_lower 2301 (1 / 2581692) (by norm_num) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℚ) ≤ 2 ^ 3647))
  decide +kernel

theorem wave_farey {n e o : ℕ} (hn : 645423 ≤ n)
    (hw : 2 ^ e * (4 * n - 1) ^ o < (12 * n) ^ o) (hl : 1054 * o < 665 * e) :
    2301 * e < 3647 * o ∧ 2966 ≤ o ∧ 4701 ≤ e ∧ 7667 ≤ e + o := by
  let A : ℚ := ((4 * n - 1 : ℕ) : ℚ)
  let B : ℚ := 12 * n
  have hA : 0 < A := by
    dsimp only [A]
    exact_mod_cast (show 0 < 4 * n - 1 by omega)
  have hAB : (2 : ℚ) ^ e < (B / A) ^ o := by
    rw [div_pow, lt_div_iff₀ (pow_pos hA _)]
    dsimp only [A, B]
    exact_mod_cast hw
  have hratio : B / A ≤ 3 / (1 - 1 / 2581692) := by
    apply (div_le_div_iff₀ hA (by norm_num)).2
    dsimp only [A, B]
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * n)]
    push_cast
    have hn' : (645423 : ℚ) ≤ n := by exact_mod_cast hn
    linarith only [hn']
  have hpow : (B / A) ^ 2301 ≤ 2 ^ 3647 :=
    (pow_le_pow_left₀ (div_nonneg (by dsimp [B]; positivity) hA.le) hratio _).trans cutoff_power
  have hcomparison : (2 : ℚ) ^ (e * 2301) < 2 ^ (3647 * o) := calc
    (2 : ℚ) ^ (e * 2301) = ((2 : ℚ) ^ e) ^ 2301 := pow_mul ..
    _ < ((B / A) ^ o) ^ 2301 := pow_lt_pow_left₀ hAB (by positivity) (by decide)
    _ = ((B / A) ^ 2301) ^ o := by rw [← pow_mul, ← pow_mul, Nat.mul_comm o]
    _ ≤ ((2 : ℚ) ^ 3647) ^ o :=
      pow_le_pow_left₀ (pow_nonneg (div_nonneg (by dsimp [B]; positivity) hA.le) _) hpow _
    _ = 2 ^ (3647 * o) := (pow_mul ..).symm
  have hnat : (2 : ℕ) ^ (e * 2301) < 2 ^ (3647 * o) := by exact_mod_cast hcomparison
  have heo := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnat
  -- The positive Farey gaps u = 665e - 1054o and v = 3647o - 2301e
  -- reconstruct the counts: o = 2301u + 665v and e = 3647u + 1054v.
  omega

end ThreeWaves

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1.H2 := by
  intro small large n k hn h1024 h8192 hk hret e o _ _ hl _ _ _
  by_cases hcut : n < 645423
  · exact small n hn hcut h1024 h8192
  · by_contra hdesc
    have hmin (i : ℕ) : n ≤ collatzStep^[i] n :=
      le_of_not_gt (fun hi => hdesc ⟨i, hi⟩)
    have hw : 2 ^ e * (4 * n - 1) ^ o < (12 * n) ^ o :=
      three_wave_cycle (by omega) (by omega) hret (fun i _ => hmin i)
    have hn' : 645423 ≤ n := by omega
    obtain ⟨hslope, ho, he, hlength⟩ := wave_farey hn' hw hl
    have hsum : e + o = k :=
      OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2.even_add_odd_card n k
    exact hdesc (large n k hn' h1024 h8192 (hsum ▸ hlength) hret ho he hl hslope hw)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R2
