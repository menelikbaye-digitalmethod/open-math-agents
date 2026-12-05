import OMAStatements.S_arxiv_2606_26311
import Mathlib

-- Proof of the Section 5 construction of arXiv:2606.26311 (Solymosi). Pell solutions
-- a(a + 1) = 3b(b + 1) give N with line points x = N/d - d at integral distance N/d + d from
-- q = (0, 2 sqrt N). Using only odd x (odd divisors d = 3^i, and the gap-2 pair -1, 1 and the
-- gap-4 pair 2b - 1, 2b + 3) makes every line distance even, so 1 and 3 never occur.
-- Divisibility of a by 3^n follows from periodicity of the Pell map modulo 3^n.

namespace OMA.Proof_arxiv_2606_26311

open OMA.S_arxiv_2606_26311

/-- The Pell-type sequence (a, b) with a(a+1) = 3b(b+1): R = 2a+1, U = 2b+1 run through
R + U√3 = (1 + √3)(2 + √3)^j. -/
def pell : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | j + 1 => (2 * (pell j).1 + 3 * (pell j).2 + 2, (pell j).1 + 2 * (pell j).2 + 1)

theorem pell_eq (j : ℕ) : (pell j).1 * ((pell j).1 + 1) = 3 * ((pell j).2 * ((pell j).2 + 1)) := by
  induction j with
  | zero => simp [pell]
  | succ j ih => simp only [pell]; nlinarith [ih]

theorem pell_ge (j : ℕ) : 2 ≤ (pell (j + 1)).1 := by
  simp only [pell]; omega

/-- The affine map (a, b) ↦ (2a + 3b + 2, a + 2b + 1) as a permutation of (ZMod M)². -/
def pellPerm (M : ℕ) : Equiv.Perm (ZMod M × ZMod M) where
  toFun p := (2 * p.1 + 3 * p.2 + 2, p.1 + 2 * p.2 + 1)
  invFun p := (2 * p.1 - 3 * p.2 - 1, 2 * p.2 - p.1)
  left_inv p := by ext <;> simp <;> ring
  right_inv p := by ext <;> simp <;> ring

theorem pell_cast (M j : ℕ) :
    (((pell j).1 : ZMod M), ((pell j).2 : ZMod M)) = (pellPerm M ^ j) (0, 0) := by
  induction j with
  | zero => simp [pell]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    simp [pell, pellPerm]

theorem pell_dvd (K : ℕ) : ∃ j, 2 ≤ (pell j).1 ∧ 3 ^ K ∣ (pell j).1 := by
  have : NeZero (3 ^ K) := ⟨by positivity⟩
  set n := orderOf (pellPerm (3 ^ K))
  have hn : 0 < n := orderOf_pos _
  have h := pell_cast (3 ^ K) n
  rw [pow_orderOf_eq_one] at h
  have h1 : ((pell n).1 : ZMod (3 ^ K)) = 0 := by
    have := congrArg Prod.fst h; simpa using this
  refine ⟨n, ?_, (ZMod.natCast_eq_zero_iff _ _).1 h1⟩
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hm]; exact pell_ge m

theorem dist_line (x y : ℤ) : eDist ((x : ℝ), 0) ((y : ℝ), 0) = |(x : ℝ) - y| := by
  unfold eDist; simp [Real.sqrt_sq_eq_abs]

theorem sqrt_four_mul (N : ℕ) : (2 * Real.sqrt N) ^ 2 = 4 * (N : ℝ) := by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring

theorem dist_q (N : ℕ) (x s : ℤ) (hs : 0 ≤ s) (h : x ^ 2 + 4 * (N : ℤ) = s ^ 2) :
    eDist (0, 2 * Real.sqrt N) ((x : ℝ), 0) = s ∧ eDist ((x : ℝ), 0) (0, 2 * Real.sqrt N) = s := by
  have hr : (x : ℝ) ^ 2 + 4 * (N : ℝ) = (s : ℝ) ^ 2 := by exact_mod_cast h
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  unfold eDist
  constructor
  · simp only [zero_sub, sub_zero, neg_sq]
    rw [sqrt_four_mul, hr, Real.sqrt_sq hs']
  · simp only [sub_zero, zero_sub, neg_sq]
    rw [sqrt_four_mul, hr, Real.sqrt_sq hs']

theorem odd_gap (x y : ℤ) (hx : Odd x) (hy : Odd y) (hne : x ≠ y) :
    |x - y| = 2 ∨ 4 ≤ |x - y| := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rcases abs_cases (2 * u + 1 - (2 * v + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem construct (N : ℕ) (hN : 6 ≤ N) (L : Finset ℤ) (y : ℤ)
    (hodd : ∀ x ∈ L, Odd x) (hsq : ∀ x ∈ L, ∃ s : ℤ, 0 ≤ s ∧ x ^ 2 + 4 * (N : ℤ) = s ^ 2)
    (hm1 : (-1 : ℤ) ∈ L) (h1 : (1 : ℤ) ∈ L) (hy : y ∈ L) (hy4 : y + 4 ∈ L) :
    ∃ P : Finset (ℝ × ℝ), L.card + 1 ≤ P.card ∧ IsIntegralPointSet P ∧
      ¬ Collinear ℝ (P : Set (ℝ × ℝ)) ∧
      (∃ q ∈ P, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * q.1 + b * q.2 ≠ c ∧
        ∀ p ∈ P, p ≠ q → a * p.1 + b * p.2 = c) ∧
      (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 2) ∧ (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 4) ∧
      ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → eDist p p' = 2 ∨ 4 ≤ eDist p p' := by
  set q : ℝ × ℝ := (0, 2 * Real.sqrt N) with hq
  set f : ℤ → ℝ × ℝ := fun x => ((x : ℝ), 0) with hf
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have hq2 : q.2 ≠ 0 := by simp [hq]; omega
  have hfinj : Function.Injective f := by
    intro x y h; simpa [hf] using congrArg Prod.fst h
  have hqnot : q ∉ L.image f := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro x _ h; exact hq2 (by rw [← h])
  set P := insert q (L.image f) with hP
  have memP : ∀ p, p ∈ P ↔ p = q ∨ ∃ x ∈ L, f x = p := by
    intro p; simp [hP]
  -- distance from q to line points
  have hqd : ∀ x ∈ L, ∃ s : ℤ, 5 ≤ s ∧ eDist q (f x) = s ∧ eDist (f x) q = s := by
    intro x hx
    obtain ⟨s, hs, h⟩ := hsq x hx
    refine ⟨s, ?_, (dist_q N x s hs h).1, (dist_q N x s hs h).2⟩
    have : (24 : ℤ) ≤ s ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith
  have hll : ∀ x y : ℤ, eDist (f x) (f y) = ((|x - y| : ℤ) : ℝ) := by
    intro x y; rw [hf, dist_line]; push_cast; rfl
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, Finset.card_insert_of_notMem hqnot, Finset.card_image_of_injective _ hfinj]
  · intro p hp p' hp'
    rcases (memP p).1 hp with rfl | ⟨x, hx, rfl⟩ <;>
      rcases (memP p').1 hp' with rfl | ⟨x', hx', rfl⟩
    · exact ⟨0, by simp [eDist]⟩
    · obtain ⟨s, _, h, _⟩ := hqd x' hx'; exact ⟨s, h⟩
    · obtain ⟨s, _, _, h⟩ := hqd x hx; exact ⟨s, h⟩
    · exact ⟨|x - x'|, hll x x'⟩
  · intro hcol
    have hsub : ({f (-1), f 1, q} : Set (ℝ × ℝ)) ⊆ (P : Set (ℝ × ℝ)) := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [Finset.mem_coe, memP]
      rcases hp with rfl | rfl | rfl
      · exact Or.inr ⟨-1, hm1, rfl⟩
      · exact Or.inr ⟨1, h1, rfl⟩
      · exact Or.inl rfl
    have h3 := hcol.subset hsub
    rw [collinear_iff_of_mem (p₀ := f (-1)) (by simp)] at h3
    obtain ⟨v, hv⟩ := h3
    obtain ⟨r1, hr1⟩ := hv (f 1) (by simp)
    obtain ⟨r2, hr2⟩ := hv q (by simp)
    have e1 := congrArg Prod.fst hr1
    have e2 := congrArg Prod.snd hr1
    have e3 := congrArg Prod.snd hr2
    simp [hf, hq, vadd_eq_add] at e1 e2 e3
    have hr1ne : r1 ≠ 0 := by rintro rfl; norm_num at e1
    have hv2 : v.2 = 0 := by
      rcases e2 with h | h <;> first | exact h | exact absurd h hr1ne
    rw [hv2, mul_zero] at e3
    exact hsN.ne' (by linarith)
  · refine ⟨q, Finset.mem_insert_self _ _, 0, 1, 0, Or.inr one_ne_zero, ?_, ?_⟩
    · simpa using hq2
    · intro p hp hpq
      rcases (memP p).1 hp with h | ⟨x, _, rfl⟩
      · exact absurd h hpq
      · simp [hf]
  · refine ⟨f (-1), (memP _).2 (Or.inr ⟨_, hm1, rfl⟩), f 1, (memP _).2 (Or.inr ⟨_, h1, rfl⟩), ?_⟩
    rw [hll]; norm_num
  · refine ⟨f y, (memP _).2 (Or.inr ⟨_, hy, rfl⟩), f (y + 4), (memP _).2 (Or.inr ⟨_, hy4, rfl⟩), ?_⟩
    rw [hll]; norm_num
  · intro p hp p' hp' hne
    rcases (memP p).1 hp with rfl | ⟨x, hx, rfl⟩ <;>
      rcases (memP p').1 hp' with rfl | ⟨x', hx', rfl⟩
    · exact absurd rfl hne
    · obtain ⟨s, hs, h, _⟩ := hqd x' hx'
      right; rw [h]; exact_mod_cast (by omega : (4 : ℤ) ≤ s)
    · obtain ⟨s, hs, _, h⟩ := hqd x hx
      right; rw [h]; exact_mod_cast (by omega : (4 : ℤ) ≤ s)
    · have hxx : x ≠ x' := fun h => hne (by rw [h])
      rw [hll]
      rcases odd_gap x x' (hodd x hx) (hodd x' hx') hxx with h | h
      · left; rw [h]; norm_num
      · right; exact_mod_cast h

theorem line_pt (N d e : ℕ) (hN : Even N) (hd : Odd d) (hde : d * e = N) :
    Odd ((e : ℤ) - d) ∧ ∃ s : ℤ, 0 ≤ s ∧ ((e : ℤ) - d) ^ 2 + 4 * (N : ℤ) = s ^ 2 := by
  have he : Even e := by
    rcases Nat.even_or_odd e with h | h
    · exact h
    · exact absurd (hde ▸ hN) (Nat.not_even_iff_odd.2 (hd.mul h))
  refine ⟨?_, (e : ℤ) + d, by positivity, ?_⟩
  · have he' : Even (e : ℤ) := by exact_mod_cast he
    have hd' : Odd (d : ℤ) := by exact_mod_cast hd
    exact he'.sub_odd hd'
  · rw [← hde]; push_cast; ring

theorem anti_pt (N i j : ℕ) (hN : 0 < N) (hi : 3 ^ i ∣ N) (hj : 3 ^ j ∣ N) (hij : i < j) :
    ((N / 3 ^ j : ℕ) : ℤ) - 3 ^ j < ((N / 3 ^ i : ℕ) : ℤ) - 3 ^ i := by
  have h3 : (3 : ℕ) ^ i < 3 ^ j := Nat.pow_lt_pow_right (by norm_num) hij
  have ei := Nat.div_mul_cancel hi
  have ej := Nat.div_mul_cancel hj
  have hpos : 0 < N / 3 ^ i := Nat.div_pos (Nat.le_of_dvd hN hi) (by positivity)
  have hlt : N / 3 ^ j < N / 3 ^ i := by
    by_contra hc
    push Not at hc
    have : N / 3 ^ i * 3 ^ i < N / 3 ^ j * 3 ^ j :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h3 hpos) (Nat.mul_le_mul_right _ hc)
    omega
  have h3' : ((3 : ℕ) ^ i : ℤ) < ((3 : ℕ) ^ j : ℤ) := by exact_mod_cast h3
  have hlt' : ((N / 3 ^ j : ℕ) : ℤ) < ((N / 3 ^ i : ℕ) : ℤ) := by exact_mod_cast hlt
  push_cast at h3'
  linarith

theorem main_proof : ∀ n : ℕ, ∃ P : Finset (ℝ × ℝ), n ≤ P.card ∧ IsIntegralPointSet P ∧
    ¬ Collinear ℝ (P : Set (ℝ × ℝ)) ∧
    (∃ q ∈ P, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * q.1 + b * q.2 ≠ c ∧
      ∀ p ∈ P, p ≠ q → a * p.1 + b * p.2 = c) ∧
    (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 2) ∧ (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 4) ∧
    ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → eDist p p' = 2 ∨ 4 ≤ eDist p p' := by
  intro n
  obtain ⟨j, ha, hd⟩ := pell_dvd n
  have hab := pell_eq j
  set a := (pell j).1
  set b := (pell j).2
  set N := a * (a + 1) with hNdef
  have hN6 : 6 ≤ N := by nlinarith
  have hNpos : 0 < N := by omega
  have hNe : Even N := Nat.even_mul_succ_self a
  have hNa : (N : ℤ) = a * (a + 1) := by push_cast [hNdef]; ring
  have hNb : (N : ℤ) = 3 * (b * (b + 1)) := by rw [hab]; push_cast; ring
  have hdvd : ∀ i ∈ Finset.range (n + 1), 3 ^ i ∣ N := fun i hi =>
    dvd_mul_of_dvd_left ((pow_dvd_pow 3 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).trans hd) _
  set g : ℕ → ℤ := fun i => ((N / 3 ^ i : ℕ) : ℤ) - 3 ^ i with hg
  set L : Finset ℤ := (Finset.range (n + 1)).image g ∪ {-1, 1, 2 * (b : ℤ) - 1, 2 * (b : ℤ) - 1 + 4}
    with hL
  have hginj : Set.InjOn g (Finset.range (n + 1)) := by
    intro i hi k hk hik
    rcases lt_trichotomy i k with h | h | h
    · exact absurd hik (anti_pt N i k hNpos (hdvd i hi) (hdvd k hk) h).ne'
    · exact h
    · exact absurd hik (anti_pt N k i hNpos (hdvd k hk) (hdvd i hi) h).ne
  have hcard : n + 1 ≤ L.card := by
    calc n + 1 = ((Finset.range (n + 1)).image g).card := by
          rw [Finset.card_image_of_injOn hginj, Finset.card_range]
      _ ≤ L.card := Finset.card_le_card Finset.subset_union_left
  have hprop : ∀ x ∈ L, Odd x ∧ ∃ s : ℤ, 0 ≤ s ∧ x ^ 2 + 4 * (N : ℤ) = s ^ 2 := by
    intro x hx
    rw [hL, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩ | hx
    · have h := line_pt N (3 ^ i) (N / 3 ^ i) hNe (Odd.pow (by decide)) (Nat.mul_div_cancel' (hdvd i hi))
      simpa [hg] using h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨by decide, 2 * a + 1, by positivity, by rw [hNa]; ring⟩
      · exact ⟨by decide, 2 * a + 1, by positivity, by rw [hNa]; ring⟩
      · exact ⟨⟨(b : ℤ) - 1, by ring⟩, 4 * b + 1, by positivity, by rw [hNb]; ring⟩
      · exact ⟨⟨(b : ℤ) + 1, by ring⟩, 4 * b + 3, by positivity, by rw [hNb]; ring⟩
  obtain ⟨P, hPc, rest⟩ := construct N hN6 L (2 * (b : ℤ) - 1) (fun x hx => (hprop x hx).1)
    (fun x hx => (hprop x hx).2) (by simp [hL]) (by simp [hL]) (by simp [hL]) (by simp [hL])
  exact ⟨P, by omega, rest⟩

end OMA.Proof_arxiv_2606_26311

open OMA.Proof_arxiv_2606_26311 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26311.main := main_proof
