import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Split the large-shift count into shared-prime multiplicities and matchings of distinct primes. -/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @IvanWest33

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- Every selected p contributes at least c copies of q to the product for 2n. -/
private theorem shift_capacity_with_reserve {n q c : ℕ} {B : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hs : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1)
    (hdiv : ∀ p ∈ B, q^c ∣ p+1) :
    B.card * c + (∑ r ∈ n.primeFactors \ B, (1 + r ^ n.factorization r).factorization q) ≤
      (2*n).factorization q := by
  classical
  let f (p : ℕ) := 1 + p ^ n.factorization p
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have heq : ∏ p ∈ n.primeFactors, f p = 2*n := hsum
  have nonzero (p : ℕ) : f p ≠ 0 := by dsimp [f]; omega
  have point (p : ℕ) (hp : p ∈ B) : c ≤ (f p).factorization q := by
    have hd : q^c ∣ f p := by simpa [f,(hs p hp).2, Nat.add_comm] using hdiv p hp
    have le := (Nat.factorization_le_iff_dvd (pow_ne_zero c hq.ne_zero) (nonzero p)).mpr hd q
    simpa [hq.factorization_pow] using le
  have used : B.card * c ≤ ∑ p ∈ B, (f p).factorization q := by
    simpa using Finset.sum_le_sum point
  have sub : B ⊆ n.primeFactors := fun p hp => (hs p hp).1
  calc
    _ ≤ (∑ p ∈ B, (f p).factorization q) + ∑ p ∈ n.primeFactors \ B, (f p).factorization q :=
      Nat.add_le_add_right used _
    _ = ∑ p ∈ n.primeFactors, (f p).factorization q := by
      rw [add_comm, Finset.sum_sdiff sub]
    _ = (2*n).factorization q := by
      rw [← heq, Nat.factorization_prod (fun p _ => nonzero p), Finsupp.finsetSum_apply]

/-- For odd q the full budget is exactly its exponent in n. -/
private theorem odd_capacity {n q c : ℕ} {B : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hodd : q ≠ 2)
    (hs : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1)
    (hdiv : ∀ p ∈ B, q^c ∣ p+1) : B.card * c ≤ n.factorization q := by
  have cap := (Nat.le_add_right _ _).trans (shift_capacity_with_reserve hn hq hs hdiv)
  simpa [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne',
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hodd] using cap

/-- Selected shifts and their distinct odd suppliers both consume the exponent of two in 2n. -/
private theorem two_capacity {n c : ℕ} {B Q : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1)
    (hd : ∀ p ∈ B, 2^c ∣ p+1)
    (hq : ∀ q ∈ Q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ∉ B) :
    B.card * c + Q.card ≤ n.factorization 2 + 1 := by
  classical
  let v (q : ℕ) := (1 + q ^ n.factorization q).factorization 2
  have sub : Q ⊆ n.primeFactors \ B := fun q h =>
    Finset.mem_sdiff.mpr ⟨(hq q h).1, (hq q h).2.2⟩
  have lower (q : ℕ) (h : q ∈ Q) : 1 ≤ v q := by
    have prime := Nat.prime_of_mem_primeFactors (hq q h).1
    obtain ⟨k, hk⟩ := (prime.odd_of_ne_two (hq q h).2.1).pow (n := n.factorization q)
    apply Nat.prime_two.factorization_pos_of_dvd (by omega)
    omega
  have cells : Q.card ≤ ∑ q ∈ n.primeFactors \ B, v q := by
    have h : Q.card ≤ ∑ q ∈ Q, v q := by simpa using Finset.sum_le_sum lower
    exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega))
  have budget := (Nat.add_le_add_left cells (B.card*c)).trans
    (shift_capacity_with_reserve hn Nat.prime_two hs hd)
  simpa [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne',
    Nat.Prime.factorization Nat.prime_two, Nat.add_comm] using budget

/-- A matching of m distinct repeated suppliers with m distinct shifts costs (c+1)m. -/
private theorem matching_budget {n c : ℕ} {Q : Finset ℕ} {g : ℕ → ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ q ∈ Q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q ≠ 1)
    (hg : Set.InjOn g Q)
    (hp : ∀ q ∈ Q, g q ∈ n.primeFactors ∧ n.factorization (g q) = 1 ∧
      q ∣ g q + 1 ∧ 2^c ∣ g q + 1) :
    Q.card * (c+1) ≤ n.factorization 2 + 1 := by
  classical
  have h := two_capacity (B := Q.image g) (Q := Q) (c := c) hn
    (by intro p h; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h; exact ⟨(hp q hq).1,(hp q hq).2.1⟩)
    (by intro p h; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h; exact (hp q hq).2.2.2)
    (by
      intro q hq
      refine ⟨(hr q hq).1,(hr q hq).2.1,?_⟩
      rintro h
      obtain ⟨r,hrr,eq⟩ := Finset.mem_image.mp h
      exact (hr q hq).2.2 (eq ▸ (hp r hrr).2.1))
  rwa [Finset.card_image_of_injOn hg, ← Nat.mul_succ] at h

/-- Bound how many large shifts can share one repeated prime divisor. -/
def H1 : Prop := ∃ M K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p+1)
    4 ≤ S.card → R.Nonempty → 12 ≤ n.factorization 2 →
    ∀ q ∈ R, K < n.factorization q → (T.filter (fun p => M < 2 ^ (p+1).factorization 2 ∧ q ∣ p+1)).card ≤ K

/-- Bound the number of distinct repeated primes that can be paired with distinct large shifts. -/
def H2 : Prop := ∃ c L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := S.filter (fun p => ∃ r ∈ S, r ∣ p+1)
    4 ≤ S.card → R.Nonempty → 12 ≤ n.factorization 2 →
    ∀ (Q : Finset ℕ) (g : ℕ → ℕ), Q ⊆ R → Set.InjOn g Q →
      (∀ q ∈ Q, g q ∈ T ∧ 2^c ∣ g q+1 ∧ q ∣ g q+1) →
      Q.card * (c+1) ≤ n.factorization 2 + 1 → Q.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨m, K, common⟩ ⟨t, L, distinct⟩
  refine ⟨max m (2^t), K*L, ?_⟩
  intro n hn
  dsimp only
  intro hcard hR ha
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := S.filter (fun p => ∃ r ∈ S, r ∣ p+1)
  let B := (T.filter (fun p => ∃ q ∈ R, q ∣ p+1)).filter
    (fun p => max m (2^t) < 2 ^ (p+1).factorization 2)
  change B.card ≤ K*L
  have memB {p} (hp : p ∈ B) :
      p ∈ T ∧ (∃ q ∈ R, q ∣ p+1) ∧ max m (2^t) < 2 ^ (p+1).factorization 2 := by
    simpa only [B, Finset.mem_filter, and_assoc] using hp
  -- Select one supplier per shift, then one representative shift per used supplier.
  let f (p : ℕ) := if h : p ∈ B then ((memB h).2.1).choose else 0
  have spec {p} (hp : p ∈ B) : f p ∈ R ∧ f p ∣ p+1 := by
    simpa only [f, dif_pos hp] using ((memB hp).2.1).choose_spec
  let Q := B.image f
  have represented {q : ℕ} (hq : q ∈ Q) : ∃ p ∈ B, f p = q := Finset.mem_image.mp hq
  let g (q : ℕ) := if h : q ∈ Q then (represented h).choose else 0
  have rep {q} (hq : q ∈ Q) : g q ∈ B ∧ f (g q) = q := by
    simpa only [g, dif_pos hq] using (represented hq).choose_spec
  have sub : Q ⊆ R := by
    intro q hq
    rw [← (rep hq).2]
    exact (spec (rep hq).1).1
  have inj : Set.InjOn g Q := by
    intro q hq r hr eq
    exact (rep hq).2.symm.trans ((congrArg f eq).trans (rep hr).2)
  have qcard : Q.card ≤ L := by
    have edge (q : ℕ) (hq : q ∈ Q) : g q ∈ T ∧ 2^t ∣ g q+1 ∧ q ∣ g q+1 := by
      obtain ⟨hp, eq⟩ := rep hq
      have above := lt_of_le_of_lt (le_max_right m (2^t)) (memB hp).2.2
      have div : 2^t ∣ g q+1 := by
        apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
        by_contra! h
        have le := Nat.pow_le_pow_right (by decide : 0<2) h.le
        omega
      exact ⟨(memB hp).1, div, by simpa only [eq] using (spec hp).2⟩
    apply distinct n hn hcard hR ha Q g sub inj edge
    refine matching_budget hn ?_ inj ?_
    · intro q hq
      have e := Finset.mem_filter.mp (sub hq)
      exact ⟨e.1,e.2.1,e.2.2⟩
    · intro q hq
      have e := Finset.mem_filter.mp (Finset.mem_filter.mp (edge q hq).1).1
      exact ⟨e.1,e.2.2,(edge q hq).2.2,(edge q hq).2.1⟩
  refine (Finset.card_le_mul_card_image (f := f) B K ?_).trans (Nat.mul_le_mul_left K qcard)
  intro q hq
  have incl : B.filter (fun p => f p = q) ⊆
      T.filter (fun p => m < 2^(p+1).factorization 2 ∧ q ∣ p+1) := by
    intro p hp
    obtain ⟨hb, eq⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(memB hb).1, lt_of_le_of_lt (le_max_left m (2^t)) (memB hb).2.2,
      eq ▸ (spec hb).2⟩
  by_cases heavy : K < n.factorization q
  · exact (Finset.card_le_card incl).trans (common n hn hcard hR ha q (sub hq) heavy)
  · have qr := Finset.mem_filter.mp (sub hq)
    have cap := odd_capacity (B := B.filter (fun p => f p = q)) (c := 1) hn
      (Nat.prime_of_mem_primeFactors qr.1) qr.2.1
      (by
        intro p hp
        have e := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (incl hp)).1).1
        exact ⟨e.1,e.2.2⟩)
      (by intro p hp; simpa using (Finset.mem_filter.mp (incl hp)).2.2)
    simp only [Nat.mul_one] at cap
    exact cap.trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
