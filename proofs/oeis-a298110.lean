import OMAStatements.S_oeis_a298110

-- Proof. With a(0) = 1, a(1) = 2, a(n+2) = 2 b(n+2) + (n+2) - b(n+1), the state is
-- st k = (b k, b (k+1), {a 0, ..., a (k+1)}). Every integer strictly between b k and b (k+1) is an
-- a-value of index <= k, b (k+1) is not, and a (n+1) - a n = 2 D n - D (n-1) + 1 for n >= 2, where
-- D k = b (k+1) - b k. Three consecutive a-values are impossible, which gives D <= 3.
-- If D avoided 1 from some point on, the a-gaps would be >= 2, then D = 2 and the a-gaps = 3,
-- contradicting the a-values b k + 1 and b k + 3. If D avoided 2, all a-gaps would be even, so
-- D = 3 is impossible and D = 1 eventually, contradicting that a-values are not b-values. If D
-- avoided 3, the pattern D = 2, D = 1 would give two adjacent a-values and so D = 3; hence D would
-- be eventually constant.

namespace P298110

open OMA.S_oeis_a298110

/-- The sequence a of the pair. -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * b (n + 2) + (n + 2) - b (n + 1)

theorem b0 : b 0 = 3 := rfl

theorem b1 : b 1 = 4 := rfl

theorem a0 : a 0 = 1 := rfl

theorem a1 : a 1 = 2 := rfl

theorem a_ss (n : ℕ) : a (n + 2) = 2 * b (n + 2) + (n + 2) - b (n + 1) := rfl

theorem A_mem (k m : ℕ) : m ∈ (st k).2.2 ↔ ∃ i, i < k + 2 ∧ a i = m := by
  induction k generalizing m with
  | zero =>
    show m ∈ ({1, 2} : Finset ℕ) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · left; rfl
      · right; rfl
  | succ k ih =>
    have e : (st (k + 1)).2.2 = insert (a (k + 2)) (st k).2.2 := rfl
    rw [e, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k + 2, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (k + 2) with h | h
      · exact Or.inr ⟨i, h, rfl⟩
      · left
        obtain rfl : i = k + 2 := by omega
        rfl

theorem b_sInf (k : ℕ) :
    b (k + 2) = sInf {m : ℕ | b (k + 1) < m ∧ m ∉ (st k).2.2} := rfl

theorem char (k : ℕ) : b k < b (k + 1) ∧ (∀ i, i < k + 1 → a i ≠ b (k + 1)) ∧
    (∀ m, b k < m → m < b (k + 1) → ∃ i, i < k + 1 ∧ a i = m) := by
  cases k with
  | zero =>
    rw [b0, b1]
    refine ⟨by norm_num, fun i hi => ?_, fun m h1 h2 => by omega⟩
    interval_cases i
    rw [a0]
    norm_num
  | succ k =>
    have hne : {m : ℕ | b (k + 1) < m ∧ m ∉ (st k).2.2}.Nonempty := by
      refine ⟨b (k + 1) + (st k).2.2.sup id + 1, ?_⟩
      simp only [Set.mem_setOf_eq]
      refine ⟨by omega, fun h => ?_⟩
      have := Finset.le_sup (f := id) h
      simp only [id] at this
      omega
    have hmem := Nat.sInf_mem hne
    rw [← b_sInf] at hmem
    simp only [Set.mem_setOf_eq] at hmem
    obtain ⟨h1, h2⟩ := hmem
    refine ⟨h1, fun i hi hai => h2 ((A_mem k _).2 ⟨i, hi, hai⟩), fun m hm1 hm2 => ?_⟩
    have hm : m ∉ {m : ℕ | b (k + 1) < m ∧ m ∉ (st k).2.2} :=
      Nat.notMem_of_lt_sInf (by rw [← b_sInf]; exact hm2)
    by_contra hcon
    apply hm
    simp only [Set.mem_setOf_eq]
    exact ⟨hm1, fun hT => hcon ((A_mem k m).1 hT)⟩

theorem hlt (k : ℕ) : b k < b (k + 1) := (char k).1

theorem hnot (k i : ℕ) (hi : i < k + 1) : a i ≠ b (k + 1) := (char k).2.1 i hi

theorem hcov (k m : ℕ) (h1 : b k < m) (h2 : m < b (k + 1)) : ∃ i, i < k + 1 ∧ a i = m :=
  (char k).2.2 m h1 h2

theorem bmono : StrictMono b := strictMono_nat_of_lt_succ hlt

theorem b_ge (k : ℕ) : k + 3 ≤ b k := by
  induction k with
  | zero => rw [b0]
  | succ k ih => have := hlt k; omega

theorem aZ (n : ℕ) : (a (n + 2) : ℤ) = 2 * b (n + 2) + (n + 2) - b (n + 1) := by
  have : b (n + 1) < b (n + 2) := hlt (n + 1)
  rw [a_ss, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem ltI (k k1 : ℕ) (h : k1 = k + 1) : b k < b k1 := by
  subst h
  exact hlt k

theorem aI (n1 n2 : ℕ) (h : n2 = n1 + 1) (hn : 2 ≤ n2) :
    (a n2 : ℤ) = 2 * b n2 + n2 - b n1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n1 = m + 1 := ⟨n1 - 1, by omega⟩
  subst h
  have e := aZ m
  rw [show m + 2 = m + 1 + 1 from rfl] at e
  push_cast at e ⊢
  linarith

theorem gapI (n1 n2 n3 : ℕ) (h2 : n2 = n1 + 1) (h3 : n3 = n2 + 1) (hn : 2 ≤ n2) :
    (a n3 : ℤ) = a n2 + 2 * (b n3 : ℤ) - 3 * b n2 + b n1 + 1 := by
  have e1 := aI n1 n2 h2 hn
  have e2 := aI n2 n3 h3 (by omega)
  have e3 : (n3 : ℤ) = n2 + 1 := by rw [h3]; push_cast; ring
  rw [e1, e2, e3]
  ring

theorem D3 (k : ℕ) : b (k + 1) ≤ b k + 3 := by
  suffices H : ∀ K, ∀ k ≤ K, b (k + 1) ≤ b k + 3 from H k k le_rfl
  intro K
  induction K with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [b0, b1]
    norm_num
  | succ K ih =>
    intro k hk
    rcases Nat.lt_or_ge k (K + 1) with hk' | hk'
    · exact ih k (by omega)
    obtain rfl : k = K + 1 := by omega
    by_contra hcon
    push_neg at hcon
    have ihI : ∀ k k1, k1 = k + 1 → k ≤ K → b k1 ≤ b k + 3 := by
      intro k k1 e hk
      subst e
      exact ih k hk
    have G1 : ∀ n, 2 ≤ n → n + 1 ≤ K + 1 → a n ≤ a (n + 1) := by
      intro n hn hK
      have g := gapI (n - 1) n (n + 1) (by omega) (by omega) hn
      have d0 := ihI (n - 1) n (by omega) (by omega)
      have d1 := ltI n (n + 1) (by omega)
      have d2 := ltI (n - 1) n (by omega)
      omega
    have G2 : ∀ n, 2 ≤ n → n + 2 ≤ K + 1 → a n + 2 ≤ a (n + 2) := by
      intro n hn hK
      have g1 := gapI (n - 1) n (n + 1) (by omega) (by omega) hn
      have g2 := gapI n (n + 1) (n + 2) (by omega) (by omega) (by omega)
      have d0 := ihI (n - 1) n (by omega) (by omega)
      have d1 := ltI n (n + 1) (by omega)
      have d2 := ltI (n - 1) n (by omega)
      have d3 := ltI (n + 1) (n + 2) (by omega)
      omega
    have G11 : ∀ n, 2 ≤ n → n + 2 ≤ K + 1 → a (n + 1) = a n + 1 →
        a (n + 2) = a (n + 1) + 1 → False := by
      intro n hn hK e1 e2
      have g1 := gapI (n - 1) n (n + 1) (by omega) (by omega) hn
      have g2 := gapI n (n + 1) (n + 2) (by omega) (by omega) (by omega)
      have d0 := ihI (n - 1) n (by omega) (by omega)
      have d1 := ltI n (n + 1) (by omega)
      have d2 := ltI (n - 1) n (by omega)
      have d3 := ltI (n + 1) (n + 2) (by omega)
      omega
    have MR : ∀ p q, 2 ≤ p → p ≤ q → q ≤ K + 1 → a p ≤ a q := by
      intro p q hp hpq
      induction q, hpq using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ q hq ih' =>
        intro hq2
        exact le_trans (ih' (by omega)) (G1 q (by omega) (by omega))
    have hb := b_ge (K + 1)
    obtain ⟨i, hi, hai⟩ := hcov (K + 1) (b (K + 1) + 1) (by omega) (by omega)
    obtain ⟨j, hj, haj⟩ := hcov (K + 1) (b (K + 1) + 2) (by omega) (by omega)
    obtain ⟨l, hl, hal⟩ := hcov (K + 1) (b (K + 1) + 3) (by omega) (by omega)
    have two : ∀ p, 5 ≤ a p → 2 ≤ p := by
      intro p hp
      by_contra hlt2
      interval_cases p
      · rw [a0] at hp; omega
      · rw [a1] at hp; omega
    have hi2 := two i (by omega)
    have hj2 := two j (by omega)
    have hl2 := two l (by omega)
    have hij : i < j := by
      by_contra hc
      have := MR j i hj2 (by omega) (by omega)
      omega
    have hjl : j < l := by
      by_contra hc
      have := MR l j hl2 (by omega) (by omega)
      omega
    have hj' : j = i + 1 := by
      by_contra hc
      have h1 := MR (i + 2) j (by omega) (by omega) (by omega)
      have h2 := G2 i hi2 (by omega)
      omega
    have hl' : l = j + 1 := by
      by_contra hc
      have h1 := MR (j + 2) l (by omega) (by omega) (by omega)
      have h2 := G2 j hj2 (by omega)
      omega
    subst hj' hl'
    have hal' : a (i + 2) = b (K + 1) + 3 := hal
    exact G11 i hi2 (by omega) (by omega) (by omega)

theorem D3I (k k1 : ℕ) (h : k1 = k + 1) : b k1 ≤ b k + 3 := by
  subst h
  exact D3 k

theorem astep (n : ℕ) (hn : 1 ≤ n) : a n ≤ a (n + 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · show a 1 ≤ a 2
    have e : a 2 = 2 * b 2 + 2 - b 1 := rfl
    have := ltI 1 2 rfl
    rw [a1, e]
    omega
  · have g := gapI (n - 1) n (n + 1) (by omega) (by omega) hn2
    have d0 := D3I (n - 1) n (by omega)
    have d1 := ltI n (n + 1) (by omega)
    omega

theorem amono (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) : a p ≤ a q := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih => exact le_trans ih (astep q (by omega))

theorem ab (n : ℕ) (hn : 2 ≤ n) : b n + n ≤ a n := by
  have e := aI (n - 1) n (by omega) hn
  have d1 := ltI (n - 1) n (by omega)
  omega

theorem apos (n : ℕ) : 1 ≤ a n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · rw [a0]
    · rw [a1]; norm_num
  · have := ab n h
    omega

theorem idx (M i : ℕ) (h : a M < a i) : M < i := by
  by_contra hle
  push_neg at hle
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have := apos M
    rw [a0] at h
    omega
  · have := amono i M hpos hle
    omega

theorem disj (n j : ℕ) : a n ≠ b j := by
  intro h
  have hbj := b_ge j
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [a0] at h; omega
    · rw [a1] at h; omega
  · rcases j with _ | j
    · have := ab n hn
      have := b_ge n
      rw [b0] at h
      omega
    · rcases Nat.lt_or_ge n (j + 1) with hnj | hnj
      · exact hnot j n hnj h
      · have h1 := ab n hn
        have h2 : b (j + 1) ≤ b n := bmono.monotone (by omega)
        omega

theorem E1 (N : ℕ) : ∃ k, N ≤ k ∧ b (k + 1) ≠ b k + 1 := by
  by_contra h
  push_neg at h
  have hlin : ∀ t, b (N + t) = b N + t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← Nat.add_assoc, h (N + t) (by omega), ih]
      omega
  have h1 := ab (b N + 2) (by omega)
  exact disj (b N + 2) (N + (a (b N + 2) - b N)) (by rw [hlin]; omega)

theorem io1 (N : ℕ) : ∃ k, N ≤ k ∧ b (k + 1) = b k + 1 := by
  by_contra h
  push_neg at h
  have h2I : ∀ k k1, k1 = k + 1 → N ≤ k → b k + 2 ≤ b k1 := by
    intro k k1 e hk
    subst e
    have := hlt k
    have := h k hk
    omega
  have A1 : ∀ n, N + 2 ≤ n → a n + 2 ≤ a (n + 1) := by
    intro n hn
    have g := gapI (n - 1) n (n + 1) (by omega) (by omega) (by omega)
    have d0 := D3I (n - 1) n (by omega)
    have d1 := h2I n (n + 1) (by omega) (by omega)
    omega
  have A2 : ∀ p q, N + 2 ≤ p → p + 1 ≤ q → a p + 2 ≤ a q := by
    intro p q hp hpq
    induction q, hpq using Nat.le_induction with
    | base => exact A1 p hp
    | succ q hq ih =>
      have := A1 q (by omega)
      omega
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = N + a (N + 2) := ⟨_, rfl⟩
  have B : ∀ k, K1 ≤ k → b (k + 1) = b k + 2 := by
    intro k hk
    have hd3 := D3 k
    have hd2 := h2I k (k + 1) rfl (by omega)
    by_contra hne
    obtain ⟨i, -, hai⟩ := hcov k (b k + 1) (by omega) (by omega)
    obtain ⟨j, -, haj⟩ := hcov k (b k + 2) (by omega) (by omega)
    have hbk := b_ge k
    have hi := idx (N + 2) i (by omega)
    have hj := idx (N + 2) j (by omega)
    rcases lt_trichotomy i j with hij | hij | hij
    · have := A2 i j (by omega) hij
      omega
    · subst hij
      omega
    · have := A2 j i (by omega) hij
      omega
  have BI : ∀ k k1, k1 = k + 1 → K1 ≤ k → b k1 = b k + 2 := by
    intro k k1 e hk
    subst e
    exact B k hk
  have C1 : ∀ n, K1 + 2 ≤ n → a (n + 1) = a n + 3 := by
    intro n hn
    have g := gapI (n - 1) n (n + 1) (by omega) (by omega) (by omega)
    have e1 := BI (n - 1) n (by omega) (by omega)
    have e2 := BI n (n + 1) (by omega) (by omega)
    omega
  have C2 : ∀ p q, K1 + 2 ≤ p → p + 1 ≤ q → a p + 3 ≤ a q := by
    intro p q hp hpq
    induction q, hpq using Nat.le_induction with
    | base => have := C1 p hp; omega
    | succ q hq ih =>
      have := C1 q (by omega)
      omega
  obtain ⟨k, hk⟩ : ∃ k, k = K1 + a (K1 + 2) := ⟨_, rfl⟩
  have e1 := B k (by omega)
  have e2 := B (k + 1) (by omega)
  obtain ⟨i, -, hai⟩ := hcov k (b k + 1) (by omega) (by omega)
  obtain ⟨j, -, haj⟩ := hcov (k + 1) (b (k + 1) + 1) (by omega) (by omega)
  have hbk := b_ge k
  have hi := idx (K1 + 2) i (by omega)
  rcases lt_trichotomy i j with hij | hij | hij
  · have := C2 i j (by omega) hij
    omega
  · subst hij
    omega
  · have := C2 j i (by have := idx (K1 + 2) j (by omega); omega) hij
    omega

theorem io2 (N : ℕ) : ∃ k, N ≤ k ∧ b (k + 1) = b k + 2 := by
  by_contra h
  push_neg at h
  have hodd : ∀ k k1, k1 = k + 1 → N ≤ k → (b k1 = b k + 1 ∨ b k1 = b k + 3) := by
    intro k k1 e hk
    subst e
    have := hlt k
    have := D3 k
    have := h k hk
    omega
  have P1 : ∀ n, N + 2 ≤ n → a (n + 1) % 2 = a n % 2 := by
    intro n hn
    have g := gapI (n - 1) n (n + 1) (by omega) (by omega) (by omega)
    have e1 := hodd (n - 1) n (by omega) (by omega)
    have e2 := hodd n (n + 1) (by omega) (by omega)
    omega
  have P2 : ∀ q, N + 2 ≤ q → a q % 2 = a (N + 2) % 2 := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => rfl
    | succ q hq ih => rw [P1 q hq, ih]
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = N + a (N + 2) := ⟨_, rfl⟩
  have B : ∀ k, K1 ≤ k → b (k + 1) = b k + 1 := by
    intro k hk
    rcases hodd k (k + 1) rfl (by omega) with e | e
    · exact e
    · exfalso
      obtain ⟨i, -, hai⟩ := hcov k (b k + 1) (by omega) (by omega)
      obtain ⟨j, -, haj⟩ := hcov k (b k + 2) (by omega) (by omega)
      have hbk := b_ge k
      have hi := P2 i (by have := idx (N + 2) i (by omega); omega)
      have hj := P2 j (by have := idx (N + 2) j (by omega); omega)
      omega
  obtain ⟨k, hk, hne⟩ := E1 K1
  exact hne (B k hk)

theorem io3 (N : ℕ) : ∃ k, N ≤ k ∧ b (k + 1) = b k + 3 := by
  by_contra h
  push_neg at h
  have hle2 : ∀ k, N ≤ k → b (k + 1) ≤ b k + 2 := by
    intro k hk
    have := D3 k
    have := h k hk
    omega
  have claim : ∀ m, N + 1 ≤ m → b (m + 1) = b m + 2 → b (m + 2) = b (m + 1) + 1 → False := by
    intro m hm e1 e2
    have g := gapI m (m + 1) (m + 2) rfl rfl (by omega)
    have hadj : a (m + 2) = a (m + 1) + 1 := by omega
    have hab := ab (m + 1) (by omega)
    have hex : ∃ k, a (m + 1) < b (k + 1) := ⟨a (m + 1), by have := b_ge (a (m + 1) + 1); omega⟩
    obtain ⟨k0, hk0, hmin⟩ : ∃ k0, a (m + 1) < b (k0 + 1) ∧
        ∀ k, k < k0 → ¬ a (m + 1) < b (k + 1) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have hk0' : b k0 ≤ a (m + 1) := by
      rcases Nat.eq_zero_or_pos k0 with h0 | hpos
      · rw [h0, b0]
        have := b_ge (m + 1)
        omega
      · have := hmin (k0 - 1) (by omega)
        rw [show k0 - 1 + 1 = k0 by omega] at this
        omega
    have hne1 := disj (m + 1) k0
    have hne2 := disj (m + 2) (k0 + 1)
    have hk0N : N ≤ k0 := by
      by_contra hlt0
      push_neg at hlt0
      have := bmono.monotone (show k0 + 1 ≤ m + 1 by omega)
      omega
    have := hle2 k0 hk0N
    omega
  by_cases hex2 : ∃ m0, N + 1 ≤ m0 ∧ b (m0 + 1) = b m0 + 2
  · obtain ⟨m0, hm0, e0⟩ := hex2
    have all2 : ∀ t, b (m0 + t + 1) = b (m0 + t) + 2 := by
      intro t
      induction t with
      | zero => simpa using e0
      | succ t ih =>
        show b (m0 + t + 1 + 1) = b (m0 + t + 1) + 2
        have h1 := hle2 (m0 + t + 1) (by omega)
        have h2 := hlt (m0 + t + 1)
        by_contra hne
        have e2 : b (m0 + t + 1 + 1) = b (m0 + t + 1) + 1 := by omega
        exact claim (m0 + t) (by omega) ih e2
    obtain ⟨k, hk, e⟩ := io1 m0
    have := all2 (k - m0)
    rw [show m0 + (k - m0) = k by omega] at this
    omega
  · push_neg at hex2
    obtain ⟨k, hk, hne⟩ := E1 (N + 1)
    have := hle2 k (by omega)
    have := hlt k
    have := hex2 k hk
    omega

end P298110

open OMA.S_oeis_a298110 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298110.main := by
  refine ⟨fun k hk => ?_, fun d hd => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact ⟨P298110.hlt k, P298110.D3 k⟩
  · have key : ∀ N, ∃ k, N ≤ k ∧ b (k + 1) = b k + d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact P298110.io1
      · exact P298110.io2
      · exact P298110.io3
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨k, hk, e⟩ := key N
    refine ⟨k + 1, ?_, by omega⟩
    simp only [Set.mem_setOf_eq]
    exact ⟨by omega, by simpa using e⟩
