import OMAStatements.S_oeis_a321266

namespace SqProof

open OMA.S_oeis_a321266

/-- The conjectured set of terms: `2^k`, `3 * 2^k`, `17 * 2^k`. -/
def InS (x : ℕ) : Prop := ∃ k : ℕ, x = 2 ^ k ∨ x = 3 * 2 ^ k ∨ x = 17 * 2 ^ k

theorem InS.pos {x : ℕ} (h : InS x) : 0 < x := by
  obtain ⟨k, h | h | h⟩ := h <;> subst h <;> positivity

theorem InS.double {x : ℕ} (h : InS x) : InS (2 * x) := by
  obtain ⟨k, h | h | h⟩ := h
  · exact ⟨k + 1, Or.inl (by rw [h]; ring)⟩
  · exact ⟨k + 1, Or.inr (Or.inl (by rw [h]; ring))⟩
  · exact ⟨k + 1, Or.inr (Or.inr (by rw [h]; ring))⟩

theorem InS.half {y : ℕ} (h : InS (2 * y)) : InS y := by
  obtain ⟨k, h | h | h⟩ := h
  · rcases k with _ | j
    · rw [pow_zero] at h
      omega
    · exact ⟨j, Or.inl (by rw [pow_succ] at h; linarith)⟩
  · rcases k with _ | j
    · simp at h
      omega
    · exact ⟨j, Or.inr (Or.inl (by rw [pow_succ] at h; linarith))⟩
  · rcases k with _ | j
    · simp at h
      omega
    · exact ⟨j, Or.inr (Or.inr (by rw [pow_succ] at h; linarith))⟩

theorem InS.odd {x : ℕ} (h : InS x) (ho : x % 2 = 1) : x = 1 ∨ x = 3 ∨ x = 17 := by
  obtain ⟨k, h | h | h⟩ := h
  · rcases k with _ | j
    · simp at h
      omega
    · rw [pow_succ] at h
      omega
  · rcases k with _ | j
    · simp at h
      omega
    · rw [pow_succ] at h
      omega
  · rcases k with _ | j
    · simp at h
      omega
    · rw [pow_succ] at h
      omega

theorem below17 {z : ℕ} (h : InS z) (hz : z < 17) :
    z ∈ ({1, 2, 3, 4, 6, 8, 12, 16} : Finset ℕ) := by
  obtain ⟨k, h | h | h⟩ := h
  · have hk : k < 5 := by
      by_contra hc
      have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> simp [h]
  · have hk : k < 3 := by
      by_contra hc
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k <;> simp [h]
  · have : 0 < 2 ^ k := by positivity
    omega

/-- `N` is a sum of squares of distinct members of the set. -/
def RepS (N : ℕ) : Prop := ∃ t : Finset ℕ, (∀ x ∈ t, InS x) ∧ ∑ x ∈ t, x ^ 2 = N

theorem rep_zero : RepS 0 := ⟨∅, by simp, by simp⟩

theorem rep_step (u : Finset ℕ) (hu : u ⊆ {1, 3, 17}) {M : ℕ} (h : RepS M) :
    RepS (4 * M + ∑ x ∈ u, x ^ 2) := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨t.image (fun x => 2 * x) ∪ u, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (ht y hy).double
    · have h3 := hu hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr (Or.inl rfl)⟩
      · exact ⟨0, Or.inr (Or.inr rfl)⟩
  · have hd : Disjoint (t.image (fun x => 2 * x)) u := by
      rw [Finset.disjoint_left]
      intro x hx hxu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have h3 := hu hxu
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      omega
    have hinj : ∀ a ∈ t, ∀ b ∈ t, (fun x => 2 * x) a = (fun x => 2 * x) b → a = b := by
      intro a _ b _ hab
      have hab' : 2 * a = 2 * b := hab
      omega
    rw [Finset.sum_union hd, Finset.sum_image hinj, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring

def offs : List ℕ := [0, 1, 9, 289, 10, 290, 298, 299]

theorem rep_o {M o : ℕ} (h : RepS M) (ho : o ∈ offs) : RepS (4 * M + o) := by
  simp only [offs, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using rep_step ∅ (by decide) h
  · simpa using rep_step {1} (by decide) h
  · simpa using rep_step {3} (by decide) h
  · simpa using rep_step {17} (by decide) h
  · simpa using rep_step {1, 3} (by decide) h
  · simpa using rep_step {1, 17} (by decide) h
  · simpa using rep_step {3, 17} (by decide) h
  · simpa using rep_step {1, 3, 17} (by decide) h

/-- A checker with fuel: peel off the last base-4 digit. -/
def chk : ℕ → ℕ → Bool
  | 0, N => N == 0
  | f + 1, N => N == 0 ||
      offs.any (fun o => decide (o ≤ N) && (N - o) % 4 == 0 && chk f ((N - o) / 4))

theorem chk_sound : ∀ f N, chk f N = true → RepS N := by
  intro f
  induction f with
  | zero =>
    intro N h
    simp only [chk, beq_iff_eq] at h
    subst h
    exact rep_zero
  | succ f ih =>
    intro N h
    simp only [chk, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with h0 | ⟨o, ho, ⟨hle, hmod⟩, hc⟩
    · subst h0
      exact rep_zero
    · have h1 := rep_o (ih _ hc) ho
      have e : 4 * ((N - o) / 4) + o = N := by omega
      rwa [e] at h1

def chunkOK (lo : ℕ) : Bool :=
  (List.range 1000).all (fun i =>
    !((lo + i) % 4 == 1 || (lo + i) % 4 == 2) || decide (lo + i ≤ 4182) || chk 10 (lo + i))

theorem chunk_use {lo : ℕ} (h : chunkOK lo = true) {N : ℕ} (h1 : lo ≤ N) (h2 : N < lo + 1000)
    (h3 : N % 4 = 1 ∨ N % 4 = 2) (h4 : 4182 < N) : chk 10 N = true := by
  have h5 := (List.all_eq_true.1 h) (N - lo) (List.mem_range.2 (by omega))
  have e : lo + (N - lo) = N := by omega
  rw [e] at h5
  cases hc : chk 10 N with
  | true => rfl
  | false =>
    rw [hc] at h5
    simp at h5
    omega

theorem c4 : chunkOK 4000 = true := by decide +kernel
theorem c5 : chunkOK 5000 = true := by decide +kernel
theorem c6 : chunkOK 6000 = true := by decide +kernel
theorem c7 : chunkOK 7000 = true := by decide +kernel
theorem c8 : chunkOK 8000 = true := by decide +kernel
theorem c9 : chunkOK 9000 = true := by decide +kernel
theorem c10 : chunkOK 10000 = true := by decide +kernel
theorem c11 : chunkOK 11000 = true := by decide +kernel
theorem c12 : chunkOK 12000 = true := by decide +kernel
theorem c13 : chunkOK 13000 = true := by decide +kernel
theorem c14 : chunkOK 14000 = true := by decide +kernel
theorem c15 : chunkOK 15000 = true := by decide +kernel
theorem c16 : chunkOK 16000 = true := by decide +kernel
theorem c17 : chunkOK 17000 = true := by decide +kernel

theorem small (N : ℕ) (h4 : 4182 < N) (hs : N < 18000) (h3 : N % 4 = 1 ∨ N % 4 = 2) :
    chk 10 N = true := by
  have hk : 4 ≤ N / 1000 ∧ N / 1000 ≤ 17 := by omega
  generalize hq : N / 1000 = q at hk
  obtain ⟨hk1, hk2⟩ := hk
  interval_cases q
  · exact chunk_use c4 (by omega) (by omega) h3 h4
  · exact chunk_use c5 (by omega) (by omega) h3 h4
  · exact chunk_use c6 (by omega) (by omega) h3 h4
  · exact chunk_use c7 (by omega) (by omega) h3 h4
  · exact chunk_use c8 (by omega) (by omega) h3 h4
  · exact chunk_use c9 (by omega) (by omega) h3 h4
  · exact chunk_use c10 (by omega) (by omega) h3 h4
  · exact chunk_use c11 (by omega) (by omega) h3 h4
  · exact chunk_use c12 (by omega) (by omega) h3 h4
  · exact chunk_use c13 (by omega) (by omega) h3 h4
  · exact chunk_use c14 (by omega) (by omega) h3 h4
  · exact chunk_use c15 (by omega) (by omega) h3 h4
  · exact chunk_use c16 (by omega) (by omega) h3 h4
  · exact chunk_use c17 (by omega) (by omega) h3 h4

/-- Every `N > 4182` with `N = 1` or `2 mod 4` is a sum of distinct squares of members. -/
theorem big : ∀ N : ℕ, (N % 4 = 1 ∨ N % 4 = 2) → 4182 < N → RepS N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hc hN
    by_cases hs : N < 18000
    · exact chk_sound _ _ (small N hN hs hc)
    · rcases hc with hc | hc
      · by_cases hM : ((N - 1) / 4) % 4 = 1 ∨ ((N - 1) / 4) % 4 = 2
        · have h1 := rep_o (o := 1) (ih ((N - 1) / 4) (by omega) hM (by omega)) (by simp [offs])
          have e : 4 * ((N - 1) / 4) + 1 = N := by omega
          rwa [e] at h1
        · have h1 := rep_o (o := 9) (ih ((N - 1) / 4 - 2) (by omega) (by omega) (by omega))
            (by simp [offs])
          have e : 4 * ((N - 1) / 4 - 2) + 9 = N := by omega
          rwa [e] at h1
      · by_cases hM : ((N - 10) / 4) % 4 = 1 ∨ ((N - 10) / 4) % 4 = 2
        · have h1 := rep_o (o := 10) (ih ((N - 10) / 4) (by omega) hM (by omega)) (by simp [offs])
          have e : 4 * ((N - 10) / 4) + 10 = N := by omega
          rwa [e] at h1
        · have h1 := rep_o (o := 290) (ih ((N - 10) / 4 - 70) (by omega) (by omega) (by omega))
            (by simp [offs])
          have e : 4 * ((N - 10) / 4 - 70) + 290 = N := by omega
          rwa [e] at h1

theorem small_sq : ∀ m < 65, m % 2 = 1 → m ≠ 1 → m ≠ 3 → m ≠ 17 → chk 10 (m * m) = true := by
  decide +kernel

/-- (A) the square of a positive non-member is a sum of distinct squares of members. -/
theorem repA : ∀ m : ℕ, 0 < m → ¬ InS m → RepS (m ^ 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hS
    rcases Nat.even_or_odd' m with ⟨y, hy | hy⟩
    · subst hy
      have hy' : ¬ InS y := fun h => hS h.double
      have h1 := rep_o (o := 0) (ih y (by omega) (by omega) hy') (by simp [offs])
      have e : 4 * y ^ 2 + 0 = (2 * y) ^ 2 := by ring
      rwa [e] at h1
    · by_cases hb : m < 65
      · have h1 : m ≠ 1 := by
          rintro rfl
          exact hS ⟨0, Or.inl rfl⟩
        have h3 : m ≠ 3 := by
          rintro rfl
          exact hS ⟨0, Or.inr (Or.inl rfl)⟩
        have h17 : m ≠ 17 := by
          rintro rfl
          exact hS ⟨0, Or.inr (Or.inr rfl)⟩
        have h2 := small_sq m hb (by omega) h1 h3 h17
        rw [← pow_two] at h2
        exact chk_sound _ _ h2
      · have e : m ^ 2 = 4 * (y * y + y) + 1 := by subst hy; ring
        have hbig : 65 * 65 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        have e2 : m ^ 2 = m * m := pow_two m
        apply big
        · left
          omega
        · omega

theorem finite_check : ∀ t ∈ ({1, 2, 3, 4, 6, 8, 12, 16} : Finset ℕ).powerset,
    ∀ x ∈ ({1, 3, 17} : Finset ℕ), (∀ z ∈ t, z < x) → ∑ z ∈ t, z ^ 2 ≠ x ^ 2 := by
  decide +kernel

theorem odd_key : ∀ u ∈ ({1, 3, 17} : Finset ℕ).powerset, (∑ z ∈ u, z ^ 2) % 4 = 0 → u = ∅ := by
  decide +kernel

/-- (B) the square of a member is not a sum of distinct squares of smaller members. -/
theorem noRepB : ∀ x : ℕ, InS x → ∀ t : Finset ℕ, (∀ z ∈ t, InS z ∧ z < x) →
    ∑ z ∈ t, z ^ 2 ≠ x ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx t ht hsum
    rcases Nat.even_or_odd' x with ⟨y, hy | hy⟩
    · subst hy
      have hodd : t.filter (fun z => z % 2 = 1) ⊆ {1, 3, 17} := by
        intro z hz
        rw [Finset.mem_filter] at hz
        have h3 := (ht z hz.1).1.odd hz.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact h3
      have hsplit := Finset.sum_filter_add_sum_filter_not t (fun z => z % 2 = 1) (fun z => z ^ 2)
      have hev : ∃ q, ∑ z ∈ t.filter (fun z => ¬ z % 2 = 1), z ^ 2 = 4 * q := by
        refine ⟨∑ z ∈ t.filter (fun z => ¬ z % 2 = 1), (z / 2) ^ 2, ?_⟩
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by omega⟩
        rw [Nat.mul_div_cancel_left _ (by norm_num)]
        ring
      obtain ⟨q, hq⟩ := hev
      have e4 : (2 * y) ^ 2 = 4 * (y * y) := by ring
      have hu0 : t.filter (fun z => z % 2 = 1) = ∅ :=
        odd_key _ (Finset.mem_powerset.2 hodd) (by omega)
      have hall : ∀ z ∈ t, z % 2 = 0 := by
        intro z hz
        by_contra hc
        have h5 : z ∈ t.filter (fun z => z % 2 = 1) := Finset.mem_filter.2 ⟨hz, by omega⟩
        rw [hu0] at h5
        simp at h5
      have hypos := hx.pos
      refine ih y (by omega) hx.half (t.image (fun z => z / 2)) ?_ ?_
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
        have h2 := hall z hz
        have hz' := ht z hz
        have e : 2 * (z / 2) = z := by omega
        refine ⟨InS.half (by rw [e]; exact hz'.1), by omega⟩
      · have hinj : ∀ a ∈ t, ∀ b ∈ t, (fun z => z / 2) a = (fun z => z / 2) b → a = b := by
          intro a ha b hb hab
          have hab' : a / 2 = b / 2 := hab
          have := hall a ha
          have := hall b hb
          omega
        rw [Finset.sum_image hinj]
        have h6 : ∑ z ∈ t, z ^ 2 = 4 * ∑ z ∈ t, (z / 2) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z hz
          obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by have := hall z hz; omega⟩
          rw [Nat.mul_div_cancel_left _ (by norm_num)]
          ring
        have e5 : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
        omega
    · have hx3 := hx.odd (by omega)
      have hx17 : x ≤ 17 := by omega
      have htL : t ∈ ({1, 2, 3, 4, 6, 8, 12, 16} : Finset ℕ).powerset := by
        rw [Finset.mem_powerset]
        intro z hz
        exact below17 (ht z hz).1 (by have := (ht z hz).2; omega)
      have hxm : x ∈ ({1, 3, 17} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hx3
      exact finite_check t htL x hxm (fun z hz => (ht z hz).2) hsum

/-- The explicit sequence. -/
def e : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 6
  | 5 => 8
  | 6 => 12
  | 7 => 16
  | 8 => 17
  | 9 => 24
  | (n + 10) => 2 * e (n + 7)

theorem e_step (n : ℕ) : e (n + 10) = 2 * e (n + 7) := by
  rw [e]

theorem e_lt : ∀ n, e n < e (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 10
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      have h1 := ih (k + 7) (by omega)
      have h2 : e (k + 10 + 1) = 2 * e (k + 7 + 1) := e_step (k + 1)
      rw [e_step, h2]
      omega

theorem e_mono : StrictMono e := strictMono_nat_of_lt_succ e_lt

theorem e_inS : ∀ n, InS (e n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 10
    · interval_cases n
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨3, by decide⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      rw [e_step]
      exact (ih (k + 7) (by omega)).double

theorem e3 (i : ℕ) (hi : 7 ≤ i) : e (i + 3) = 2 * e i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 7 := ⟨i - 7, by omega⟩
  exact e_step j

theorem chain (i0 : ℕ) (h0 : 7 ≤ i0) : ∀ k : ℕ, ∃ i, 7 ≤ i ∧ e i = e i0 * 2 ^ k := by
  intro k
  induction k with
  | zero => exact ⟨i0, h0, by simp⟩
  | succ k ih =>
    obtain ⟨i, hi, hie⟩ := ih
    refine ⟨i + 3, by omega, ?_⟩
    rw [e3 i hi, hie]
    ring

theorem e_surj : ∀ x : ℕ, InS x → ∃ i, e i = x := by
  intro x hx
  obtain ⟨k, h | h | h⟩ := hx
  · by_cases hk : k < 4
    · interval_cases k
      · exact ⟨0, by rw [h]; decide⟩
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨3, by rw [h]; decide⟩
      · exact ⟨5, by rw [h]; decide⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      obtain ⟨i, _, hi⟩ := chain 7 (le_refl _) j
      refine ⟨i, ?_⟩
      have e7 : e 7 = 16 := by decide
      rw [hi, h, e7]
      ring
  · by_cases hk : k < 3
    · interval_cases k
      · exact ⟨2, by rw [h]; decide⟩
      · exact ⟨4, by rw [h]; decide⟩
      · exact ⟨6, by rw [h]; decide⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      obtain ⟨i, _, hi⟩ := chain 9 (by norm_num) j
      refine ⟨i, ?_⟩
      have e9 : e 9 = 24 := by decide
      rw [hi, h, e9]
      ring
  · obtain ⟨i, _, hi⟩ := chain 8 (by norm_num) k
    refine ⟨i, ?_⟩
    have e8 : e 8 = 17 := by decide
    rw [hi, h, e8]

theorem a_eq_e : ∀ n, a n = e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [a]
    have hset : ∀ m : ℕ, (∃ s : Finset (Fin n), ∑ i ∈ s, (a i) ^ 2 = m ^ 2) ↔
        (∃ s : Finset (Fin n), ∑ i ∈ s, (e i) ^ 2 = m ^ 2) := by
      intro m
      have hcongr : ∀ s : Finset (Fin n), ∑ i ∈ s, (a i) ^ 2 = ∑ i ∈ s, (e i) ^ 2 := by
        intro s
        apply Finset.sum_congr rfl
        intro i _
        rw [ih i i.isLt]
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨s, by rw [← hcongr]; exact hs⟩
      · rintro ⟨s, hs⟩
        exact ⟨s, by rw [hcongr]; exact hs⟩
    have hinj : ∀ s : Finset (Fin n), ∀ i ∈ s, ∀ j ∈ s,
        (fun i : Fin n => e i) i = (fun i : Fin n => e i) j → i = j := by
      intro s i _ j _ hij
      exact Fin.ext (e_mono.injective hij)
    have hmem : e n ∈ {m : ℕ | 0 < m ∧ ¬ ∃ s : Finset (Fin n), ∑ i ∈ s, (a i) ^ 2 = m ^ 2} := by
      refine ⟨(e_inS n).pos, ?_⟩
      rw [hset]
      rintro ⟨s, hs⟩
      refine noRepB (e n) (e_inS n) (s.image (fun i : Fin n => e i)) ?_ ?_
      · intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨e_inS i, e_mono i.isLt⟩
      · rw [Finset.sum_image (hinj s)]
        exact hs
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    rintro m ⟨hm0, hm⟩
    by_contra hlt
    have hlt' : m < e n := by omega
    apply hm
    rw [hset]
    by_cases hS : InS m
    · obtain ⟨j, rfl⟩ := e_surj m hS
      have hj : j < n := e_mono.lt_iff_lt.1 hlt'
      exact ⟨{⟨j, hj⟩}, by simp⟩
    · obtain ⟨t, ht, hsum⟩ := repA m hm0 hS
      refine ⟨Finset.univ.filter (fun i : Fin n => e i ∈ t), ?_⟩
      have himg : (Finset.univ.filter (fun i : Fin n => e i ∈ t)).image (fun i : Fin n => e i)
          = t := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hx
          have h1 : x ^ 2 ≤ ∑ z ∈ t, z ^ 2 :=
            Finset.single_le_sum (f := fun z => z ^ 2) (fun _ _ => Nat.zero_le _) hx
          rw [hsum] at h1
          have hxm : x ≤ m := by
            by_contra hc
            have : m + 1 ≤ x := by omega
            have : (m + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left this 2
            nlinarith
          obtain ⟨j, rfl⟩ := e_surj x (ht x hx)
          have hj : j < n := e_mono.lt_iff_lt.1 (lt_of_le_of_lt hxm hlt')
          exact ⟨⟨j, hj⟩, hx, rfl⟩
      rw [← hsum]
      conv_rhs => rw [← himg]
      rw [Finset.sum_image (hinj _)]

end SqProof

theorem OMA.solution : type_of% @OMA.S_oeis_a321266.main := by
  intro n hn
  rw [SqProof.a_eq_e, SqProof.a_eq_e]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have e1 : k + 10 - 1 = k + 9 := by omega
  have e2 : k + 10 - 4 = k + 6 := by omega
  rw [e1, e2]
  rcases k with _ | j
  · decide
  · exact SqProof.e_step j
