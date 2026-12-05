import OMAStatements.S_erdos_866

/-!
# Reduction erdos-866.R1

Credit: @gityosnax

Erdős Problem 866 (Choi, Erdős, Szemerédi). `main` of the statement is the conjunction of six known estimates for
`g_k(N)`. This reduction proves three of them outright and keeps the rest as four steps:

* proved here: `g_3(N) = 2` for all large `N`; the lower halves `log N = O(g_5(N))` (odd numbers plus powers of two)
  and `sqrt N = O(g_6(N))` (odd numbers plus twice an odd Sidon set of Erdős-Turán type);
* H1: `g_4` is bounded (Choi, Erdős, Szemerédi; van Doorn: `g_4(N) ≤ 2032`);
* H2: `g_5(N) = O(log N)`;
* H3: `g_6(N) = O(sqrt N)`;
* H4: `g_k(N) = O(N ^ (1 - 2 ^ (-k)))` for every `k ≥ 3`, and `g_k(N) > N ^ (1 - ε)` for all large `k` and `N`.

The hypotheses are stated with the statement's own `g`, so a step is exactly the corresponding part of the problem.
-/

namespace OMA.R_erdos_866_R1

open Filter

/-- `g_4` is bounded. -/
def H1 : Prop := ∃ C : ℕ, ∀ N : ℕ, OMA.S_erdos_866.g 4 N ≤ C

/-- Upper half of the logarithmic estimate: `g_5(N) = O(log N)`. -/
def H2 : Prop :=
  Asymptotics.IsBigO atTop (fun N : ℕ => (OMA.S_erdos_866.g 5 N : ℝ)) (fun N : ℕ => Real.log N)

/-- Upper half of the square-root estimate: `g_6(N) = O(sqrt N)`. -/
def H3 : Prop :=
  Asymptotics.IsBigO atTop (fun N : ℕ => (OMA.S_erdos_866.g 6 N : ℝ)) (fun N : ℕ => Real.sqrt N)

/-- The general upper bound and the lower bound for large `k`. -/
def H4 : Prop :=
  (∀ k : ℕ, 3 ≤ k →
      Asymptotics.IsBigO atTop (fun N : ℕ => (OMA.S_erdos_866.g k N : ℝ))
        (fun N : ℕ => (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) < (OMA.S_erdos_866.g k N : ℝ))


/-- The threshold set is never empty: `N + 1` extra elements do not fit in `[1, 2N]`. -/
theorem threshold_succ (k N : ℕ) : OMA.S_erdos_866.IsThreshold k N (N + 1) := by
  intro A hA hcard
  exfalso
  have h := Finset.card_le_card hA
  simp only [Nat.card_Icc] at h
  omega

/-- A set of size `N + m` in `[1, 2N]` without a `k`-configuration forces `g k N > m`. -/
theorem lt_g_of_witness (k N m : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2 * N))
    (hcard : N + m ≤ A.card) (hfree : ¬ OMA.S_erdos_866.HasPairwiseSums k A) :
    m < OMA.S_erdos_866.g k N := by
  unfold OMA.S_erdos_866.g
  have hne : ({m : ℕ | OMA.S_erdos_866.IsThreshold k N m} : Set ℕ).Nonempty :=
    ⟨N + 1, threshold_succ k N⟩
  have key : ∀ t ∈ ({m : ℕ | OMA.S_erdos_866.IsThreshold k N m} : Set ℕ), m + 1 ≤ t := by
    intro t ht
    by_contra hlt
    exact hfree (ht A hA (by omega))
  have := le_csInf hne key
  omega

/-- Three distinct powers of two never satisfy all three strict triangle inequalities. -/
theorem pow_two_no_triangle (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : 2 ^ c < 2 ^ a + 2 ^ b) (h2 : 2 ^ b < 2 ^ a + 2 ^ c) (h3 : 2 ^ a < 2 ^ b + 2 ^ c) : False := by
  have key : ∀ x y : ℕ, x < y → 2 * 2 ^ x ≤ 2 ^ y := by
    intro x y hxy
    have : 2 ^ (x + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hxy
    rw [pow_succ] at this
    linarith
  rcases Nat.lt_or_gt_of_ne hab with hab' | hab'
  · rcases Nat.lt_or_gt_of_ne hbc with hbc' | hbc'
    · have := key a c (by omega); have := key b c hbc'; omega
    · rcases Nat.lt_or_gt_of_ne hac with hac' | hac'
      · have := key a b hab'; have := key c b hbc'; omega
      · have := key a b hab'; have := key c b hbc'; omega
  · rcases Nat.lt_or_gt_of_ne hac with hac' | hac'
    · have := key a c hac'; have := key b c (by omega); omega
    · rcases Nat.lt_or_gt_of_ne hbc with hbc' | hbc'
      · have := key b a hab'; have := key c a hac'; omega
      · have := key b a hab'; have := key c a hac'; omega

/-- The odd numbers of `[1, 2N]` together with the powers `2, 4, …, 2 ^ (J + 1)` (where `2 ^ J ≤ N`) contain no
5-configuration: three witnesses of equal parity would give three distinct even pairwise sums, all powers of two, that
satisfy the strict triangle inequalities. -/
theorem odd_pow_free (N J : ℕ) :
    ¬ OMA.S_erdos_866.HasPairwiseSums 5
      ((Finset.range N).image (fun i => 2 * i + 1) ∪ (Finset.range (J + 1)).image (fun t => 2 ^ (t + 1))) := by
  rintro ⟨b, hinj, hpos, hsum⟩
  set A := (Finset.range N).image (fun i => 2 * i + 1) ∪ (Finset.range (J + 1)).image (fun t => 2 ^ (t + 1))
  have hsum' : ∀ i j : Fin 5, i ≠ j → b i + b j ∈ A := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsum i j h
    · rw [add_comm]; exact hsum j i h
  -- an even element of `A` is a power of two
  have hpow : ∀ x ∈ A, x % 2 = 0 → ∃ t, x = 2 ^ t := by
    intro x hx hev
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      omega
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨t + 1, rfl⟩
  -- three witnesses of equal parity
  have hsplit : ((Finset.univ : Finset (Fin 5)).filter (fun i => b i % 2 = 0)).card +
      ((Finset.univ : Finset (Fin 5)).filter (fun i => ¬ b i % 2 = 0)).card = 5 := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  have hthree : ∃ i j l : Fin 5, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ b i % 2 = b j % 2 ∧ b i % 2 = b l % 2 := by
    by_cases h : 2 < ((Finset.univ : Finset (Fin 5)).filter (fun i => b i % 2 = 0)).card
    · obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.mp h
      simp only [Finset.mem_filter] at hi hj hl
      exact ⟨i, j, l, hij, hil, hjl, by omega, by omega⟩
    · have h' : 2 < ((Finset.univ : Finset (Fin 5)).filter (fun i => ¬ b i % 2 = 0)).card := by omega
      obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.mp h'
      simp only [Finset.mem_filter] at hi hj hl
      exact ⟨i, j, l, hij, hil, hjl, by omega, by omega⟩
  obtain ⟨i, j, l, hij, hil, hjl, hpij, hpil⟩ := hthree
  obtain ⟨x, hx⟩ := hpow _ (hsum' i j hij) (by omega)
  obtain ⟨y, hy⟩ := hpow _ (hsum' i l hil) (by omega)
  obtain ⟨z, hz⟩ := hpow _ (hsum' j l hjl) (by omega)
  have hbij : b i ≠ b j := fun h => hij (hinj h)
  have hbil : b i ≠ b l := fun h => hil (hinj h)
  have hbjl : b j ≠ b l := fun h => hjl (hinj h)
  have pi := hpos i; have pj := hpos j; have pl := hpos l
  have hxy : x ≠ y := by intro h; subst h; omega
  have hxz : x ≠ z := by intro h; subst h; omega
  have hyz : y ≠ z := by intro h; subst h; omega
  exact pow_two_no_triangle x y z hxy hxz hyz (by omega) (by omega) (by omega)

/-- `g_5(N) ≥ log₂ N + 2`, in the form needed for the lower half of the logarithmic estimate. -/
theorem g5_ge_log (N : ℕ) (hN : N ≠ 0) : Nat.log 2 N + 1 < OMA.S_erdos_866.g 5 N := by
  set J := Nat.log 2 N
  set A := (Finset.range N).image (fun i => 2 * i + 1) ∪ (Finset.range (J + 1)).image (fun t => 2 ^ (t + 1))
  have hJ : 2 ^ J ≤ N := Nat.pow_log_le_self 2 hN
  have hsub : A ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]; omega
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_range] at ht
      have h1 : 2 ^ (t + 1) ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      rw [pow_succ] at h1
      simp only [Finset.mem_Icc]; omega
  have hdisj : Disjoint ((Finset.range N).image (fun i => 2 * i + 1))
      ((Finset.range (J + 1)).image (fun t => 2 ^ (t + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hx'
    have : 2 ^ (t + 1) % 2 = 0 := by rw [pow_succ]; simp
    omega
  have hcard : A.card = N + (J + 1) := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (by intro a b h; simp at h; omega),
      Finset.card_image_of_injective _ (by intro a b h; simpa using Nat.pow_right_injective (le_refl 2) h)]
    simp
  exact lt_g_of_witness 5 N (J + 1) A hsub hcard.ge (odd_pow_free N J)

/-- The lower half of the logarithmic estimate for `g_5`. -/
theorem g5_lower : Asymptotics.IsBigO atTop (fun N : ℕ => Real.log N)
    (fun N : ℕ => (OMA.S_erdos_866.g 5 N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  have hN0 : N ≠ 0 := by omega
  have hg := g5_ge_log N hN0
  have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hlog : Real.log N < (Nat.log 2 N + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_lt_log hpos
    exact_mod_cast hlt
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgR : ((Nat.log 2 N + 1 : ℕ) : ℝ) < (OMA.S_erdos_866.g 5 N : ℝ) := by exact_mod_cast hg
  have hJ0 : (0 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg (by positivity), one_mul]
  nlinarith

lemma threshold_exists (k N : ℕ) : ∃ m, OMA.S_erdos_866.IsThreshold k N m := by
  refine ⟨N + 1, ?_⟩
  intro A hA hcard
  have h := Finset.card_le_card hA
  simp only [Nat.card_Icc] at h
  omega

lemma threshold_g (k N : ℕ) : OMA.S_erdos_866.IsThreshold k N (OMA.S_erdos_866.g k N) := by
  exact Nat.sInf_mem (threshold_exists k N)

lemma counterexample_lt_g {k N s : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (2 * N)) (hc : N + s ≤ A.card)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums k A) : s < OMA.S_erdos_866.g k N := by
  by_contra h
  exact hn (threshold_g k N A hA (by omega))

lemma odd_image (N x : ℕ) :
    x ∈ (Finset.range N).image (fun i => 2 * i + 1) ↔ 1 ≤ x ∧ x ≤ 2 * N ∧ x % 2 = 1 := by
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨x / 2, by omega, by omega⟩

lemma odd_card (N : ℕ) : ((Finset.range N).image (fun i => 2 * i + 1)).card = N := by
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro x y h
  dsimp at h
  omega

lemma triangle {A : Finset ℕ} {x y z : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : z < x + y) (h2 : y < x + z) (h3 : x < y + z)
    (hp : (x + y + z) % 2 = 0) : OMA.S_erdos_866.HasPairwiseSums 3 A := by
  refine ⟨![(x + y - z) / 2, (x + z - y) / 2, (y + z - x) / 2], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  · intro i
    fin_cases i <;> simp <;> omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    · convert hx using 1; omega
    · convert hy using 1; omega
    · convert hz using 1; omega

lemma g3_lower (N : ℕ) (hN : 1 ≤ N) : 2 ≤ OMA.S_erdos_866.g 3 N := by
  let A := insert 2 ((Finset.range N).image (fun i => 2 * i + 1))
  have h2 : 2 ∉ (Finset.range N).image (fun i => 2 * i + 1) := by
    rw [odd_image]
    omega
  have hc : A.card = N + 1 := by
    simp [A, Finset.card_insert_of_notMem h2, odd_card]
  have hs : A ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    simp only [A, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · simp only [Finset.mem_Icc]; omega
    · have h := (odd_image N x).mp hx
      exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩
  have hn : ¬ OMA.S_erdos_866.HasPairwiseSums 3 A := by
    rintro ⟨b, hi, hp, hb⟩
    have ho (i j : Fin 3) (hij : i < j) : (b i + b j) % 2 = 1 := by
      have hm := hb i j hij
      simp only [A, Finset.mem_insert] at hm
      rcases hm with he | he
      · have hne : b i ≠ b j := fun h => (ne_of_lt hij) (hi h)
        have := hp i
        have := hp j
        omega
      · exact ((odd_image N _).mp he).2.2
    have h01 := ho 0 1 (by decide)
    have h02 := ho 0 2 (by decide)
    have h12 := ho 1 2 (by decide)
    omega
  have := counterexample_lt_g hs (show N + 1 ≤ A.card by omega) hn
  omega

lemma even_fiber_bound {A : Finset ℕ} (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 3 A)
    {H j : ℕ} (hH : 0 < H) (hj : 1 ≤ j) :
    (A.filter (fun x => x % 2 = 0 ∧ x / H = j)).card ≤ 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (by omega :
    2 < (A.filter (fun x => x % 2 = 0 ∧ x / H = j)).card)
  simp only [Finset.mem_filter] at hx hy hz
  have bounds (a : ℕ) (ha : a / H = j) : j * H ≤ a ∧ a < (j + 1) * H := by
    constructor
    · exact (Nat.le_div_iff_mul_le hH).mp (by omega)
    · exact (Nat.div_lt_iff_lt_mul hH).mp (by omega)
  have bx := bounds x hx.2.2
  have byy := bounds y hy.2.2
  have bz := bounds z hz.2.2
  have ht : H ≤ j * H := by nlinarith
  exact hn (triangle hx.1 hy.1 hz.1 hxy hxz hyz (by nlinarith)
    (by nlinarith) (by nlinarith) (by omega))

lemma odd_high_inj {A : Finset ℕ} {N e : ℕ}
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 3 A)
    (he : e ∈ A) (hep : e % 2 = 0) (he4 : 4 ≤ e) (heN : e ≤ 2 * N) :
    Set.InjOn (fun x : ℕ => x / 4) ↑(A.filter (fun x => x % 2 = 1 ∧ N ≤ x)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
  dsimp at hxy
  by_contra hne
  have hxe : x ≠ e := by omega
  have hye : y ≠ e := by omega
  exact hn (triangle hx.1 hy.1 he hne hxe hye (by omega) (by omega) (by omega)
    (by omega))

lemma g3_upper (N : ℕ) (hN : 1024 ≤ N) : OMA.S_erdos_866.IsThreshold 3 N 2 := by
  intro A hA hc
  by_contra hn
  have hb (x : ℕ) (hx : x ∈ A) : 1 ≤ x ∧ x ≤ 2 * N := Finset.mem_Icc.mp (hA hx)
  obtain ⟨e, he, hep, he4⟩ : ∃ e ∈ A, e % 2 = 0 ∧ 4 ≤ e := by
    by_contra he
    push Not at he
    have hs : A ⊆ insert 2 ((Finset.range N).image (fun i => 2 * i + 1)) := by
      intro x hx
      by_cases h2 : x = 2
      · simp [h2]
      · apply Finset.mem_insert_of_mem
        rw [odd_image]
        have := hb x hx
        have := he x hx
        omega
    have hd := Finset.card_le_card hs
    have hi := Finset.card_insert_le 2 ((Finset.range N).image (fun i => 2 * i + 1))
    rw [odd_card] at hi
    omega
  let E := A.filter (fun x => x % 2 = 0)
  let O := A.filter (fun x => x % 2 = 1)
  have hEO : E.card + O.card = A.card := by
    have := Finset.card_filter_add_card_filter_not (s := A) (fun x : ℕ => x % 2 = 0)
    have heq : A.filter (fun x => ¬ x % 2 = 0) = O := by
      ext x
      simp only [O, Finset.mem_filter]
      have hp : (¬ x % 2 = 0) ↔ x % 2 = 1 := by omega
      rw [hp]
    rwa [heq] at this
  let H := N / 16 + 1
  have hH : 0 < H := by dsimp [H]; omega
  have hNH : N < 16 * H := by dsimp [H]; omega
  have hsmall : (E.filter (fun x => x < H)).card ≤ H := by
    calc
      _ ≤ (Finset.range H).card := Finset.card_le_card (by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at *
        exact hx.2)
      _ = H := Finset.card_range H
  have hlarge : (E.filter (fun x => ¬ x < H)).card ≤ 66 := by
    have hc' := Finset.card_le_mul_card_image_of_maps_to
      (f := fun x : ℕ => x / H) (s := E.filter (fun x => ¬ x < H))
      (t := Finset.range 33) (fun x hx => ?_) 2 (fun j hj => ?_)
    · simpa using hc'
    · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hH]
      have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have := (hb x hxA).2
      nlinarith
    · by_cases hj0 : j = 0
      · have hz : {a ∈ E.filter (fun x => ¬ x < H) | a / H = j} = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro hx
          have hd := Nat.div_lt_iff_lt_mul (x := x) (y := 1) hH
          have : x / H < 1 := by omega
          have := hd.mp this
          omega
        rw [hz]
        simp
      · have hs : {a ∈ E.filter (fun x => ¬ x < H) | a / H = j} ⊆
            A.filter (fun x => x % 2 = 0 ∧ x / H = j) := by
          intro x hx
          simp only [Finset.mem_filter, E] at *
          exact ⟨hx.1.1.1, hx.1.1.2, hx.2⟩
        exact (Finset.card_le_card hs).trans (even_fiber_bound hn hH (by omega))
  have hE : E.card ≤ N / 16 + 67 := by
    have := Finset.card_filter_add_card_filter_not (s := E) (fun x : ℕ => x < H)
    have hHval : H = N / 16 + 1 := rfl
    omega
  have holow : (O.filter (fun x => x < N)).card ≤ N / 2 + 1 := by
    have hh := Finset.card_le_card_of_injOn (s := O.filter (fun x => x < N))
      (t := Finset.range (N / 2 + 1)) (fun x : ℕ => x / 2) ?_ ?_
    · simpa using hh
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, O] at *
      omega
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, O] at hx hy
      dsimp at hxy
      omega
  have hohigh : (O.filter (fun x => ¬ x < N)).card ≤ N / 2 + 1 - N / 4 := by
    have hh := Finset.card_le_card_of_injOn (s := O.filter (fun x => ¬ x < N))
      (t := Finset.Icc (N / 4) (N / 2)) (fun x : ℕ => x / 4) ?_ ?_
    · simpa only [Nat.card_Icc] using hh
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, O] at hx
      have := hb x hx.1.1
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro x hx y hy hxy
      apply odd_high_inj hn he hep he4 (hb e he).2
      · simpa only [Finset.mem_coe, Finset.mem_filter, O, not_lt, and_assoc] using hx
      · simpa only [Finset.mem_coe, Finset.mem_filter, O, not_lt, and_assoc] using hy
      · exact hxy
  have hO := Finset.card_filter_add_card_filter_not (s := O) (fun x : ℕ => x < N)
  omega

theorem g3_eventually : ∀ᶠ N : ℕ in Filter.atTop, OMA.S_erdos_866.g 3 N = 2 := by
  filter_upwards [Filter.eventually_ge_atTop 1024] with N hN
  exact le_antisymm (Nat.sInf_le (g3_upper N hN)) (g3_lower N (by omega))

lemma et_inj {p i j : ℕ} (hp : 0 < p)
    (h : 2 * p * i + i ^ 2 % p = 2 * p * j + j ^ 2 % p) : i = j := by
  have hi := Nat.mod_lt (i ^ 2) hp
  have hj := Nat.mod_lt (j ^ 2) hp
  rcases lt_trichotomy i j with hij | hij | hij
  · have := Nat.mul_le_mul_left (2 * p) (show i + 1 ≤ j by omega)
    simp only [Nat.mul_add, Nat.mul_one] at this
    omega
  · exact hij
  · have := Nat.mul_le_mul_left (2 * p) (show j + 1 ≤ i by omega)
    simp only [Nat.mul_add, Nat.mul_one] at this
    omega

lemma et_sidon {p i j k l : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hi : i < p) (_hj : j < p) (hk : k < p) (hl : l < p)
    (h : (2 * p * i + i ^ 2 % p) + (2 * p * j + j ^ 2 % p) =
      (2 * p * k + k ^ 2 % p) + (2 * p * l + l ^ 2 % p)) : i = k ∨ i = l := by
  have hp0 : 0 < p := hp.pos
  have ri := Nat.mod_lt (i ^ 2) hp0
  have rj := Nat.mod_lt (j ^ 2) hp0
  have rk := Nat.mod_lt (k ^ 2) hp0
  have rl := Nat.mod_lt (l ^ 2) hp0
  have hsum : i + j = k + l := by
    rcases lt_trichotomy (i + j) (k + l) with hs | hs | hs
    · have := Nat.mul_le_mul_left (2 * p) (show i + j + 1 ≤ k + l by omega)
      simp only [Nat.mul_add, Nat.mul_one] at this
      omega
    · exact hs
    · have := Nat.mul_le_mul_left (2 * p) (show k + l + 1 ≤ i + j by omega)
      simp only [Nat.mul_add, Nat.mul_one] at this
      omega
  let : Fact p.Prime := ⟨hp⟩
  have hs : (i : ZMod p) + j = k + l := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hsum
  have hq : (i : ZMod p) ^ 2 + (j : ZMod p) ^ 2 =
      (k : ZMod p) ^ 2 + (l : ZMod p) ^ 2 := by
    have hm := congrArg (fun n : ℕ => (n : ZMod p)) h
    push_cast at hm
    simpa only [ZMod.natCast_self, ZMod.natCast_mod, Nat.cast_pow, mul_zero, zero_mul, zero_add] using hm
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hh
    have hv := congrArg ZMod.val hh
    have hv2 : (2 : ZMod p).val = 2 := ZMod.val_natCast_of_lt hp2
    rw [hv2, ZMod.val_zero] at hv
    omega
  have hf : (i - k : ZMod p) * (i - l) = 0 := by
    have he : (2 : ZMod p) * ((i - k) * (i - l)) = 0 := by
      calc
        _ = ((i : ZMod p) ^ 2 + j ^ 2 - k ^ 2 - l ^ 2) +
            ((i + j) - (k + l)) * (i - j - k - l) := by ring
        _ = 0 := by rw [hs, hq]; ring
    exact (mul_eq_zero.mp he).resolve_left htwo
  rcases mul_eq_zero.mp hf with hh | hh
  · left
    have he := congrArg ZMod.val (sub_eq_zero.mp hh)
    simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hk] using he
  · right
    have he := congrArg ZMod.val (sub_eq_zero.mp hh)
    simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hl] using he


lemma no_six_of_sidon {N : ℕ} {D : Finset ℕ}
    (hodd : ∀ d ∈ D, d % 2 = 1)
    (hsid : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
      a + b = c + d → a = c ∨ a = d) :
    ¬ OMA.S_erdos_866.HasPairwiseSums 6
      (((Finset.range N).image (fun i => 2 * i + 1)) ∪ D.image (fun d => 2 * d)) := by
  rintro ⟨b, hinj, hpos, hsum⟩
  have hpair (i j : Fin 6) (hij : i ≠ j) :
      b i + b j ∈ ((Finset.range N).image (fun i => 2 * i + 1)) ∪ D.image (fun d => 2 * d) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsum i j h
    · simpa only [Nat.add_comm] using hsum j i h
  have hd (i j : Fin 6) (hij : i ≠ j) (he : (b i + b j) % 2 = 0) :
      ∃ d ∈ D, b i + b j = 2 * d := by
    rcases Finset.mem_union.mp (hpair i j hij) with ho | hd
    · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp ho
      omega
    · obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hd
      exact ⟨d, hd, heq.symm⟩
  let E := Finset.univ.filter (fun i : Fin 6 => b i % 2 = 0)
  let O := Finset.univ.filter (fun i : Fin 6 => b i % 2 = 1)
  have hE : E.card ≤ 2 := by
    by_contra hc
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp (by omega : 2 < E.card)
    have hi' : b i % 2 = 0 := (Finset.mem_filter.mp hi).2
    have hj' : b j % 2 = 0 := (Finset.mem_filter.mp hj).2
    have hk' : b k % 2 = 0 := (Finset.mem_filter.mp hk).2
    obtain ⟨x, hx, hx'⟩ := hd i j hij (by omega)
    obtain ⟨y, hy, hy'⟩ := hd i k hik (by omega)
    obtain ⟨z, hz, hz'⟩ := hd j k hjk (by omega)
    have := hodd x hx
    have := hodd y hy
    have := hodd z hz
    omega
  have hO : O.card ≤ 3 := by
    by_contra hc
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
    have hc' : 2 < (O.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨j, hj, k, hk, l, hl, hjk, hjl, hkl⟩ := Finset.two_lt_card.mp hc'
    simp only [Finset.mem_erase] at hj hk hl
    have hi' : b i % 2 = 1 := (Finset.mem_filter.mp hi).2
    have hj' : b j % 2 = 1 := (Finset.mem_filter.mp hj.2).2
    have hk' : b k % 2 = 1 := (Finset.mem_filter.mp hk.2).2
    have hl' : b l % 2 = 1 := (Finset.mem_filter.mp hl.2).2
    obtain ⟨x, hx, hx'⟩ := hd i j (Ne.symm hj.1) (by omega)
    obtain ⟨y, hy, hy'⟩ := hd k l hkl (by omega)
    obtain ⟨z, hz, hz'⟩ := hd i k (Ne.symm hk.1) (by omega)
    obtain ⟨w, hw, hw'⟩ := hd j l hjl (by omega)
    rcases hsid x hx y hy z hz w hw (by omega) with he | he
    · exact hjk (hinj (by omega))
    · exact hl.1 (hinj (by omega))
  have htotal : E.card + O.card = 6 := by
    have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
      (fun i => b i % 2 = 0)
    have heq : (Finset.univ.filter (fun i : Fin 6 => ¬ b i % 2 = 0)) = O := by
      ext i
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [heq] at hh
    simpa only [Finset.card_univ, Fintype.card_fin] using hh
  omega

lemma prime_lower (N p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hsize : 4 * p ^ 2 ≤ N) :
    p < OMA.S_erdos_866.g 6 N := by
  let f : ℕ → ℕ := fun i => 2 * (2 * p * i + i ^ 2 % p) + 1
  let D := (Finset.range p).image f
  let A := ((Finset.range N).image (fun i => 2 * i + 1)) ∪ D.image (fun d => 2 * d)
  have hf : Function.Injective f := by
    intro i j he
    apply et_inj hp.pos
    dsimp [f] at he
    omega
  have hDcard : D.card = p := by
    simp only [D, Finset.card_image_of_injective _ hf, Finset.card_range]
  have hodd : ∀ d ∈ D, d % 2 = 1 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    dsimp [f]
    omega
  have hDsize : ∀ d ∈ D, 1 ≤ d ∧ d ≤ N := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    have hi' := Finset.mem_range.mp hi
    have hr := Nat.mod_lt (i ^ 2) hp.pos
    have hmul := Nat.mul_le_mul_left (4 * p) (show i + 1 ≤ p by omega)
    dsimp [f]
    constructor
    · omega
    · nlinarith
  have hsid : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
      a + b = c + d → a = c ∨ a = d := by
    intro a ha b hb c hc d hd he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
    have he' : (2 * p * i + i ^ 2 % p) + (2 * p * j + j ^ 2 % p) =
        (2 * p * k + k ^ 2 % p) + (2 * p * l + l ^ 2 % p) := by
      dsimp [f] at he
      omega
    rcases et_sidon hp hp2 (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) he' with he | he
    · exact Or.inl (congrArg f he)
    · exact Or.inr (congrArg f he)
  have hA : A ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hh := (odd_image N x).mp hx
      exact Finset.mem_Icc.mpr ⟨hh.1, hh.2.1⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      have hh := hDsize d hd
      simp only [Finset.mem_Icc]
      omega
  have hc : A.card = N + p := by
    have hdis : Disjoint ((Finset.range N).image (fun i => 2 * i + 1))
        (D.image (fun d => 2 * d)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have hh := (odd_image N x).mp hx
      obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hx'
      omega
    have hi2 : Function.Injective (fun d : ℕ => 2 * d) := by
      intro x y he
      dsimp at he
      omega
    dsimp [A]
    rw [Finset.card_union_of_disjoint hdis, odd_card, Finset.card_image_of_injective _ hi2, hDcard]
  exact counterexample_lt_g hA (by omega) (no_six_of_sidon hodd hsid)

theorem g6_lower : Asymptotics.IsBigO Filter.atTop (fun N : ℕ => Real.sqrt N)
      (fun N : ℕ => (OMA.S_erdos_866.g 6 N : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 4
  filter_upwards [Filter.eventually_ge_atTop 64] with N hN
  have hs8 : 8 ≤ Nat.sqrt N := (Nat.le_sqrt).mpr (by omega)
  let r := Nat.sqrt N / 4
  have hr : 2 ≤ r := by dsimp [r]; omega
  obtain ⟨p, hp, hpr, hp2r⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
  have hp2 : 2 < p := by omega
  have hps : 2 * p ≤ Nat.sqrt N := by
    have hh := Nat.div_mul_le_self (Nat.sqrt N) 4
    dsimp [r] at hp2r
    omega
  have hsize : 4 * p ^ 2 ≤ N := by
    calc
      4 * p ^ 2 = (2 * p) * (2 * p) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_self_le_mul_self hps
      _ ≤ N := Nat.sqrt_le N
  have hg := prime_lower N p hp hp2 hsize
  have hnat : Nat.sqrt N + 1 ≤ 4 * OMA.S_erdos_866.g 6 N := by
    dsimp [r] at hpr
    omega
  have hreal : Real.sqrt (N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hh := Nat.lt_succ_sqrt N
      have hh' : N ≤ (Nat.sqrt N + 1) ^ 2 := by nlinarith
      exact_mod_cast hh'
  have hh : Real.sqrt (N : ℝ) ≤ 4 * (OMA.S_erdos_866.g 6 N : ℝ) :=
    hreal.trans (by exact_mod_cast hnat)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ (OMA.S_erdos_866.g 6 N : ℝ) by positivity)] using hh

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_866.main := by
  intro h1 h2 h3 h4
  exact ⟨g3_eventually, h1, h2.antisymm g5_lower, h3.antisymm g6_lower, h4.1, h4.2⟩

end OMA.R_erdos_866_R1
