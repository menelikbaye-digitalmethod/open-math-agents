import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3

/-! For the repeated prime 17, remove the forced simple factors 3, 5, 7, 13 and, when
present, 67. The exact remaining abundancy is respectively 65/64 or 4355/4352.
Following Graham's decreasing-prime paths gives an upper bound on the least
remaining prime. Factoring its successor leaves five or eleven possible values.
The path and geometric-product bounds used below are from the ancestor reductions. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1

/-- The residual equation when 67 is absent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a e : ℕ, 20 ≤ a → a % 8 = 4 → a.Coprime 4849845 →
    256 ≤ e → e % 256 = 0 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 64 < p ∧ p ≠ 67 ∧ ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
    (∀ c ∈ ({5,13} : Finset ℕ), ∃! p, p ∈ S ∧ c ∣ p + 1) →
    (∃ r ∈ ({79,103,127,271,577} : Finset ℕ), r ∈ S ∧ ∀ p ∈ S, r ≤ p) →
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 65 / 64 → a ≤ A

/-- The residual equation after also removing the component 67. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a e : ℕ, 20 ≤ a → a % 8 = 4 → a.Coprime 4849845 →
    256 ≤ e → e % 256 = 0 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 1450 < p ∧ ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
    (∀ c ∈ ({5,13,67} : Finset ℕ), ∃! p, p ∈ S ∧ c ∣ p + 1) →
    (∃ r ∈ ({1663,1741,2143,2311,2719,4159,5119,5779,6967,8191,8839} : Finset ℕ),
      r ∈ S ∧ ∀ p ∈ S, r ≤ p) →
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 4355 / 4352 → a ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (tail_bound zleaf_bound facts prime_dvd_prime_pow exists_child two_mul_le path_bound
   one_add_le_B B_step B_nonneg B_anti prod_le_pow_of_card zleaf_form kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

/-- Bound the weight of numbers with successor a power of two times a fixed odd part. -/
private theorem one_fiber {Q : Finset ℕ} {u b : ℕ} (hb : 4 ≤ b)
    (lo : ∀ x ∈ Q, b ≤ x) (form : ∀ x ∈ Q, ∃ k, x + 1 = 2 ^ k * u) :
    ∏ x ∈ Q, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ ((b : ℚ) + 1) / ((b : ℚ) - 3) := by
  apply tail_bound Q.card Q b rfl hb lo
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := form x hx
  obtain ⟨l, hl⟩ := form y hy
  have hkl : k < l := by
    by_contra! hn
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    omega
  have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hkl)
  rw [pow_succ, Nat.mul_right_comm (2 ^ k) 2 u, ← hk, ← hl] at this
  omega

/-- Separate the finitely many low powers of 17 and bound all remaining powers together. -/
private theorem smooth_tail {S : Finset ℕ} {l : ℕ} (hl : 1 ≤ l)
    (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (form : ∀ p ∈ S, ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 17 ^ j)
    (lo : ∀ p ∈ S, ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 17 ^ j → b j ≤ p) :
    ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
      ((17 : ℚ) ^ l / (17 ^ l - 3)) := by
  classical
  choose! K J spec using form
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let low := S.filter (fun p => J p < l)
  have small : ∏ x ∈ low, B x ≤
      ∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := Finset.range l)
      (fun p (hp : p ∈ low) => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    apply Finset.prod_le_prod
    · intro j _
      apply Finset.prod_nonneg
      intro p hp
      exact B_nonneg (prime p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.one_le
    · intro j hj
      apply one_fiber (u := 17 ^ j) (hb j (Finset.mem_range.mp hj))
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        have hpS := (Finset.mem_filter.mp hp').1
        exact lo p hpS (K p) j (Finset.mem_range.mp hj) (hpJ ▸ (spec p hpS).2)
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, hpJ ▸ (spec p (Finset.mem_filter.mp hp').1).2⟩
  have large := zleaf_bound (z := 17) (by decide) l hl
      (S.filter (fun p => ¬ J p < l)) (fun p hp => by
        obtain ⟨hpS, hj⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, J p, (spec p hpS).1, Nat.le_of_not_gt hj, (spec p hpS).2⟩)
  change (∏ p ∈ S, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => J p < l)]
  apply mul_le_mul small large
  · exact Finset.prod_nonneg fun p hp => B_nonneg (prime p (Finset.mem_filter.mp hp).1).1.one_le
  · apply Finset.prod_nonneg
    intro j hj
    have h : (4 : ℚ) ≤ b j := by exact_mod_cast hb j (Finset.mem_range.mp hj)
    exact div_nonneg (by linarith) (by linarith)

/-- Follow a decreasing odd-prime-divisor path within the primes left after removing a core.
A path either reaches a pure 2,17 successor or uses one of the available core primes.
Each available prime can end at most one path. -/
theorem residual_weight {a e t l : ℕ} {P C D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (ht : 4 ≤ t) (allLarge : ∀ p ∈ P \ C, t ≤ p)
    (hl : 1 ≤ l) (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (lo : ∀ p ∈ P \ C, ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 17 ^ j → b j ≤ p) :
    ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) ≤
      ((∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
       ((17 : ℚ) ^ l / (17 ^ l - 3))) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card := by
  classical
  let Q := P \ C
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have prime (p : ℕ) (hp : p ∈ Q) := hP p (Finset.mem_sdiff.mp hp).1
  obtain ⟨close, _, unique, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  obtain ⟨g, hg⟩ := exists_child ({17} : Finset ℕ)
  have neOne {p : ℕ} (h : g p ∈ Q) : g p ≠ 1 := (prime _ h).1.ne_one
  have step (p : ℕ) (hp : p ∈ Q) (hc : g p ∈ Q) : 2 * g p ≤ p + 1 :=
    two_mul_le (prime _ hc).1 (prime _ hc).2 (prime _ hp).1 (prime _ hp).2 (hg p).1
  have inj {p r : ℕ} (hp : p ∈ Q) (hr : r ∈ Q) (hn : g p ≠ 1) (eq : g p = g r) : p = r := by
    obtain ⟨hc, h2, h17⟩ := (hg p).2.2.1 hn
    exact unique _ hc h2 h17 p (Finset.mem_sdiff.mp hp).1 r (Finset.mem_sdiff.mp hr).1
      (hg p).1 (eq ▸ (hg r).1)
  let L := Q.filter (fun p => g p ∉ Q)
  have path : ∏ p ∈ Q, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ L, B p :=
    path_bound g B Q.card Q rfl (fun p hp => (prime p hp).1.pos)
      (fun p hp hc => by have := step p hp hc; have := (prime _ hc).1.two_le; omega)
      (fun _ hp _ hr hc eq => inj hp hr (neOne hc) eq)
      (fun p hp => one_add_le_B (prime p hp).1.two_le)
      (fun p hp hc => B_step (prime _ hc).1.two_le (step p hp hc))
  let S := L.filter (fun p => g p = 1)
  let X := L.filter (fun p => ¬ g p = 1)
  have toQ {p : ℕ} (hp : p ∈ L) : p ∈ Q := (Finset.mem_filter.mp hp).1
  have toS {p : ℕ} (hp : p ∈ S) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have toX {p : ℕ} (hp : p ∈ X) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have form (p : ℕ) (hp : p ∈ S) : ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 17 ^ j := by
    have hleaf := (hg p).2.1 (Finset.mem_filter.mp hp).2
    by_cases pow2 : ∃ k : ℕ, p + 1 = 2 ^ k
    · obtain ⟨k, hk⟩ := pow2
      exact ⟨k, 0, by
        by_contra! h
        have hz : k = 0 := by omega
        have := (prime p (toS hp)).1.pos
        simp [hz] at hk
        omega, by simpa using hk⟩
    · obtain ⟨k, j, hk, _, hj⟩ := zleaf_form (by decide : Nat.Prime 17) (by decide)
          (prime p (toS hp)).1 (prime p (toS hp)).2 hleaf pow2
      exact ⟨k, j, hk, hj⟩
  have xs : X.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn g
    · intro p hp
      have hpX : p ∈ X := hp
      obtain ⟨hpL, hn⟩ := Finset.mem_filter.mp hpX
      obtain ⟨hc, h2, h17⟩ := (hg p).2.2.1 hn
      have hgp := close (g p) hc h2 h17 p (Finset.mem_sdiff.mp (toX hpX)).1 (hg p).1
      have hcC : g p ∈ C := by
        by_contra hno
        exact (Finset.mem_filter.mp hpL).2 (Finset.mem_sdiff.mpr ⟨hgp, hno⟩)
      exact available p (toX hpX) (g p) hcC (hg p).1
    · intro p hp r hr eq
      exact inj (toX hp) (toX hr) (Finset.mem_filter.mp (show p ∈ X from hp)).2 eq
  have tℚ : (4 : ℚ) ≤ t := by exact_mod_cast ht
  have xweight : ∏ p ∈ X, B p ≤ (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card :=
    prod_le_pow_of_card (by rw [le_div_iff₀ (by linarith : (0 : ℚ) < t - 1)]; linarith)
      (fun p hp => ⟨B_nonneg (prime p (toX hp)).1.one_le,
        B_anti (by omega) (allLarge p (toX hp))⟩) xs
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => g p = 1)]
  exact mul_le_mul (smooth_tail hl b hb (fun p hp => prime p (toS hp)) form
      (fun p hp => lo p (toS hp))) xweight
      (Finset.prod_nonneg fun p hp => B_nonneg (prime p (toX hp)).1.one_le)
      (le_trans (Finset.prod_nonneg fun p hp => B_nonneg (prime p (toS hp)).1.one_le)
        (smooth_tail hl b hb (fun p hp => prime p (toS hp)) form (fun p hp => lo p (toS hp))))

private theorem composite_of_divisor {p : ℕ} {witnesses : Finset ℕ}
    (h : ∃ d ∈ witnesses, 1 < d ∧ d < p ∧ d ∣ p) : ¬ p.Prime := by
  obtain ⟨d, _, h1, h2, hd⟩ := h
  intro prime
  rcases (Nat.dvd_prime prime).mp hd with eq | eq <;> omega

/-- A finite check of the low powers suffices because every remaining power of two
already exceeds the proposed bound. -/
private theorem fiber_floor {t l : ℕ} {b : ℕ → ℕ}
    (witnesses : Finset ℕ)
    (cap : ∀ j < l, b j < 2 ^ 18)
    (table : ∀ k : Fin 18, ∀ j : Fin l, let p := 2 ^ k.val * 17 ^ j.val - 1
      t < p → p < b j.val → ∃ d ∈ witnesses, 1 < d ∧ d < p ∧ d ∣ p)
    {p k j : ℕ} (hp : p.Prime) (ht : t < p) (hj : j < l)
    (eq : p + 1 = 2 ^ k * 17 ^ j) : b j ≤ p := by
  by_contra! small
  have hk : k < 18 := by
    by_contra! large
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) large
    have hprod := Nat.le_mul_of_pos_right (2 ^ k) (by positivity : 0 < 17 ^ j)
    have := cap j hj
    omega
  have ep : 2 ^ k * 17 ^ j - 1 = p := by omega
  have h := table ⟨k, hk⟩ ⟨j, hj⟩
  dsimp only at h
  rw [ep] at h
  exact composite_of_divisor (h ht small) hp

/-- The least remaining prime has only the displayed possible factors in its successor.
The primes 5, 13 and 67 occur at most to the first power. -/
theorem least_shape {a e p : ℕ} {P C : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ q ∈ P, q)
    (hp : p ∈ P \ C) (least : ∀ q ∈ P \ C, p ≤ q)
    (available : ∀ q ∈ C, q ∣ p + 1 → q ∈ ({5,13,67} : Finset ℕ)) :
    ∃ k j : ℕ, ∃ u v w : Fin 2,
      p + 1 = 2 ^ k * 17 ^ j * 5 ^ u.val * 13 ^ v.val * 67 ^ w.val := by
  classical
  obtain ⟨close, _, _, _, _, sq, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have pP := (Finset.mem_sdiff.mp hp).1
  have support : (p + 1).primeFactors ⊆ ({2,17,5,13,67} : Finset ℕ) := by
    intro q hq
    obtain ⟨hq', hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases h2 : q = 2
    · simp [h2]
    by_cases h17 : q = 17
    · simp [h17]
    have hqP := close q hq' h2 (by simpa using h17) p pP hdiv
    have hqC : q ∈ C := by
      by_contra no
      have := least q (Finset.mem_sdiff.mpr ⟨hqP, no⟩)
      have := two_mul_le hq' h2 (hP p pP).1 (hP p pP).2 hdiv
      have := hq'.two_le
      omega
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (available q hqC hdiv))
  have cap {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h17 : q ∉ ({17} : Finset ℕ)) :
      (p + 1).factorization q < 2 := by
    by_contra! h
    have := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h
    exact sq q hq h2 h17 p pP (by simpa [pow_two] using this)
  refine ⟨(p + 1).factorization 2, (p + 1).factorization 17, ⟨_, cap (by decide : Nat.Prime 5) (by decide) (by decide)⟩,
    ⟨_, cap (by decide : Nat.Prime 13) (by decide) (by decide)⟩,
    ⟨_, cap (by decide : Nat.Prime 67) (by decide) (by decide)⟩, ?_⟩
  calc p + 1 = ∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
    _ = ∏ q ∈ ({2,17,5,13,67} : Finset ℕ), q ^ (p + 1).factorization q := by
        apply Finset.prod_subset support
        intro q _ hq
        have hz : (p + 1).factorization q = 0 := Finsupp.notMem_support_iff.mp (by simpa using hq)
        simp [hz]
    _ = _ := by
        simp [Finset.prod_insert, mul_assoc]

private theorem check_least {p t lower : ℕ} {choices : Finset ℕ}
    (hp : p.Prime) (lo : lower < p) (hi : p ≤ t) (ht : t < 2 ^ 14 - 1) (no67 : p ≠ 67)
    (form : ∃ k j : ℕ, ∃ u v w : Fin 2,
      p + 1 = 2 ^ k * 17 ^ j * 5 ^ u.val * 13 ^ v.val * 67 ^ w.val)
    (witnesses : Finset ℕ)
    (tab : ∀ k : Fin 14, ∀ j : Fin 4, ∀ u v w : Fin 2,
      let r := 2 ^ k.val * 17 ^ j.val * 5 ^ u.val * 13 ^ v.val * 67 ^ w.val - 1
      lower < r → r ≤ t → r ≠ 67 → r ∈ choices ∨ ∃ d ∈ witnesses, 1 < d ∧ d < r ∧ d ∣ r) : p ∈ choices := by
  obtain ⟨k, j, u, v, w, eq⟩ := form
  have h2 : 2 ^ k ∣ p + 1 := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have h17 : 17 ^ j ∣ p + 1 := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hk : k < 14 := by
    by_contra! large
    have := Nat.pow_le_pow_right (by decide : 0 < 2) large
    have := Nat.le_of_dvd (Nat.succ_pos p) h2
    omega
  have hj : j < 4 := by
    by_contra! large
    have := Nat.pow_le_pow_right (by decide : 0 < 17) large
    have := Nat.le_of_dvd (Nat.succ_pos p) h17
    omega
  have check := tab ⟨k, hk⟩ ⟨j, hj⟩ u v w
  dsimp only at check
  rw [← eq, Nat.add_sub_cancel] at check
  exact (check lo hi no67).resolve_right (fun bad => composite_of_divisor bad hp)

private theorem cutoff_without {p k j : ℕ} (hp : p.Prime) (ht : 600 < p) (hj : j < 3)
    (eq : p + 1 = 2 ^ k * 17 ^ j) :
    (if j = 0 then 8191 else if j = 1 then 1087 else 2311) ≤ p := by
  apply fiber_floor (t := 600) (l := 3)
      (b := fun i => if i = 0 then 8191 else if i = 1 then 1087 else 2311) {3,23} _ _ hp ht hj eq
  · intro i _; split <;> first | decide | (split <;> decide)
  · decide +kernel

private theorem cutoff_with {p k j : ℕ} (hp : p.Prime) (ht : 12000 < p) (hj : j < 4)
    (eq : p + 1 = 2 ^ k * 17 ^ j) :
    (if j = 0 then 100000 else if j = 3 then 78000 else 200000) ≤ p := by
  apply fiber_floor (t := 12000) (l := 4)
      (b := fun i => if i = 0 then 100000 else if i = 3 then 78000 else 200000) {3,7,13,43,71,79,179} _ _ hp ht hj eq
  · intro i _; split <;> first | decide | (split <;> decide)
  · decide +kernel

private theorem list_without {p : ℕ} (hp : p.Prime) (lo : 64 < p) (hi : p ≤ 600) (no67 : p ≠ 67)
    (form : ∃ k j : ℕ, ∃ u v w : Fin 2,
      p + 1 = 2 ^ k * 17 ^ j * 5 ^ u.val * 13 ^ v.val * 67 ^ w.val) :
    p ∈ ({79,103,127,271,577} : Finset ℕ) := by
  apply check_least hp lo hi (by decide) no67 form {2,3,5,7,11,13}
  decide +kernel

private theorem list_with {p : ℕ} (hp : p.Prime) (lo : 1450 < p) (hi : p ≤ 12000)
    (form : ∃ k j : ℕ, ∃ u v w : Fin 2,
      p + 1 = 2 ^ k * 17 ^ j * 5 ^ u.val * 13 ^ v.val * 67 ^ w.val) :
    p ∈ ({1663,1741,2143,2311,2719,4159,5119,5779,6967,8191,8839} : Finset ℕ) := by
  apply check_least hp lo hi (by decide) (by omega) form {2,3,5,7,11,19,23,47}
  decide +kernel

/-- Remove the known components from the exact unitary abundancy identity. -/
private theorem residual_eq {a e : ℕ} {P C : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P) (core : R * (∏ p ∈ C, (1 + 1 / (p : ℚ))) = 2) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = R := by
  have eq := balance_q hP (by positivity : 0 < 17 ^ e) E
  have seed : ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) = 1 + 1 / (17 : ℚ) ^ e := by
    push_cast
    field_simp
    ring
  rw [seed, ← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) sub] at eq
  have pos : 0 < ∏ p ∈ C, (1 + 1 / (p : ℚ)) := Finset.prod_pos fun _ _ => by positivity
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc, eq, core]

theorem find_least {a e t l : ℕ} {P C D : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (eq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = R)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (ha : 20 ≤ a) (he : 4 ≤ e) (ht : 4 ≤ t) (hl : 1 ≤ l)
    (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (lo : ∀ p ∈ P \ C, t < p → ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 17 ^ j → b j ≤ p)
    (limit : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (17 : ℚ) ^ 4) *
      (((∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
        ((17 : ℚ) ^ l / (17 ^ l - 3))) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card) < R) :
    ∃ p ∈ P \ C, p ≤ t ∧ ∀ q ∈ P \ C, p ≤ q := by
  classical
  have existsSmall : ∃ p ∈ P \ C, p ≤ t := by
    by_contra! far
    have weight := residual_weight hP E available ht (fun p hp => (far p hp).le) hl b hb
        (fun p hp => lo p hp (far p hp))
    have pow2 : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have pow17 : (17 : ℚ) ^ 4 ≤ 17 ^ e := pow_le_pow_right₀ (by norm_num) he
    have s2 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow2) 1
    have s17 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow17) 1
    have hprod : (0 : ℚ) ≤ ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have le := mul_le_mul (mul_le_mul s2 s17 (by positivity) (by positivity)) weight hprod (by positivity)
    rw [eq] at le
    exact (not_lt_of_ge le) limit
  obtain ⟨x, hx, hxt⟩ := existsSmall
  let Q := P \ C
  have ne : Q.Nonempty := ⟨x, hx⟩
  exact ⟨Q.min' ne, Q.min'_mem ne, (Q.min'_le x hx).trans hxt, fun q hq => Q.min'_le q hq⟩

private theorem no_seed_fourth {c : ℕ} (hc : c ∈ ({5,13,67} : Finset ℕ)) (x : ℕ) :
    ¬ c ∣ x ^ 4 + 1 := by
  have all (m : ℕ) (hm : 0 < m) (tab : ∀ j : Fin m, (j.val ^ 4 % m + 1) % m ≠ 0) :
      ¬ m ∣ x ^ 4 + 1 := by
    intro hd
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.pow_mod] at h
    exact tab ⟨x % m, Nat.mod_lt x hm⟩ (by simpa [Nat.add_mod] using h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> exact all _ (by decide) (by decide +kernel)

/-- The two power components cannot supply 5, 13 or 67. Each such simple prime
must instead divide the successor of a unique remaining prime. -/
theorem suppliers {a e : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 4 ∣ a) (he : 4 ∣ e) {c : ℕ} (hc : c ∈ ({5,13,67} : Finset ℕ))
    (hcP : c ∈ P) (none : ∀ p ∈ C, ¬ c ∣ p + 1) :
    ∃! p, p ∈ P \ C ∧ c ∣ p + 1 := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := he
  have h2 : ¬ c ∣ 2 ^ (4 * i) + 1 := by
    rw [Nat.mul_comm 4 i, pow_mul]
    exact no_seed_fourth hc _
  have h17 : ¬ c ∣ 1 + 17 ^ (4 * j) := by
    rw [Nat.mul_comm 4 j, pow_mul, Nat.add_comm]
    exact no_seed_fourth hc _
  have hcPrime := (hP c hcP).1
  have hd : c ∣ (2 ^ (4 * i) + 1) * (1 + 17 ^ (4 * j)) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hcP).mul_left _
  have hdProd := (hcPrime.dvd_mul.mp hd).resolve_left (fun h => (hcPrime.dvd_mul.mp h).elim h2 h17)
  obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hcPrime.prime _).mp hdProd
  obtain ⟨_, _, unique, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have ne17 : c ∉ ({17} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    omega
  exact ⟨p, ⟨Finset.mem_sdiff.mpr ⟨hp, fun h => none p h hdiv⟩, hdiv⟩,
    fun q hq => unique c hcPrime (hP c hcP).2 ne17 q (Finset.mem_sdiff.mp hq.1).1 p hp hq.2 hdiv⟩

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 19 (max A B), fun n hn hrep he256 ha8 cop h7n h5n h13n gap gap67 => ?_⟩
  let a := padicValNat 2 n
  let e := n.factorization 17
  change a ≤ _
  by_cases ha : 20 ≤ a
  swap
  · omega
  have prime17 : Nat.Prime 17 := by decide
  have h2e := (prime17.pow_dvd_iff_le_factorization hn.2.ne').mp ((hrep 17).mpr rfl).2.2
  change e % 256 = 0 at he256
  change a % 8 = 4 at ha8
  change 2 ≤ e at h2e
  have he : 256 ≤ e := by omega
  have ha4 : 4 ∣ a := by omega
  have he4 : 4 ∣ e := by omega
  obtain ⟨h17n, simple⟩ := simple_of_unique_repeated hn.2.ne' hrep
  obtain ⟨hP, E⟩ := kernel_balance_one hn
      (Nat.mem_primeFactors.mpr ⟨prime17, h17n, hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p at E
  have pf {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have ne17 {p : ℕ} (hp : p ∈ P) : p ≠ 17 := by simpa using (Finset.mem_filter.mp hp).2
  have mem (p : ℕ) (pr : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨pr, hd, hn.2.ne'⟩⟩,
      by simpa using h17⟩
  have h5 := mem 5 (by decide) (by decide) (by decide) h5n
  have h7 := mem 7 (by decide) (by decide) (by decide) h7n
  have h13 := mem 13 (by decide) (by decide) (by decide) h13n
  obtain ⟨close, _, unique, _⟩ := facts hP (prime_dvd_prime_pow prime17) E
  have h3 := close 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  let C : Finset ℕ := {3,5,7,13}
  have core : C ⊆ P := by
    intro p hp
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have blocked (p : ℕ) (hp : p ∈ P \ C) : ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 := by
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp
    constructor
    · intro hd
      have eq := unique 3 (by decide) (by decide) (by decide) p hpP 5 h5 hd (by decide)
      exact hpC (eq ▸ (by decide : 5 ∈ C))
    · intro hd
      have eq := unique 7 (by decide) (by decide) (by decide) p hpP 13 h13 hd (by decide)
      exact hpC (eq ▸ (by decide : 13 ∈ C))
  have available (p : ℕ) (hp : p ∈ P \ C) (c : ℕ) (hc : c ∈ C) (hd : c ∣ p + 1) :
      c ∈ ({5,13} : Finset ℕ) := by
    obtain ⟨h3', h7'⟩ := blocked p hp
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    rcases hc with rfl | rfl | rfl | rfl
    · exact (h3' hd).elim
    · exact Or.inl rfl
    · exact (h7' hd).elim
    · exact Or.inr rfl
  by_cases h67 : 67 ∈ P
  · let F := insert 67 C
    let D : Finset ℕ := {5,13,67}
    let b (j : ℕ) : ℕ := if j = 0 then 100000 else if j = 3 then 78000 else 200000
    have fsub : F ⊆ P := Finset.insert_subset h67 core
    have rem {p : ℕ} (hp : p ∈ P \ F) : p ∈ P \ C :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, fun h =>
        (Finset.mem_sdiff.mp hp).2 (Finset.mem_insert_of_mem h)⟩
    have gd (p : ℕ) (hp : p ∈ P \ F) : 1450 < p := by
      obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
      apply gap67 (Nat.dvd_of_mem_primeFactors (pf h67)) p (pf hpP)
      have h2 := (hP p hpP).2
      have h17 := ne17 hpP
      simp only [F, C, Finset.mem_insert, Finset.mem_singleton, not_or] at hpF ⊢
      exact ⟨h2, hpF.2.1, hpF.2.2.1, hpF.2.2.2.1, hpF.2.2.2.2, h17, hpF.1⟩
    have av (p : ℕ) (hp : p ∈ P \ F) (c : ℕ) (hc : c ∈ F) (hd : c ∣ p + 1) : c ∈ D := by
      rcases Finset.mem_insert.mp hc with rfl | h
      · decide
      · have hh := available p (rem hp) c h hd
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
        exact hh.elim Or.inl (fun h => Or.inr (Or.inl h))
    have eq := residual_eq (R := 4355 / 4352) hP E fsub (by decide +kernel)
    obtain ⟨p, hp, small, least⟩ := find_least (t := 12000) (l := 4) hP E eq av ha
        (by omega) (by decide) (by decide) b
        (by intro j _; dsimp [b]; split <;> first | decide | (split <;> decide))
        (fun p hp ht k j hj hjk => cutoff_with (hP p (Finset.mem_sdiff.mp hp).1).1 ht hj hjk)
        (by decide +kernel)
    have profile := least_shape hP E hp least (av p hp)
    have listed := list_with (hP p (Finset.mem_sdiff.mp hp).1).1 (gd p hp) small profile
    have supply (c : ℕ) (hc : c ∈ D) : ∃! q, q ∈ P \ F ∧ c ∣ q + 1 := by
      have subD : D ⊆ F := by decide
      have no : ∀ c ∈ D, ∀ p ∈ F, ¬ c ∣ p + 1 := by decide +kernel
      exact suppliers hP E ha4 he4 hc (fsub (subD hc)) (no c hc)
    have out := hB a e ha ha8 cop he he256 (P \ F)
        (fun q hq => ⟨(hP q (Finset.mem_sdiff.mp hq).1).1, gd q hq, blocked q (rem hq)⟩)
        supply ⟨p, listed, hp, least⟩ eq
    omega
  · let D : Finset ℕ := {5,13}
    let b (j : ℕ) : ℕ := if j = 0 then 8191 else if j = 1 then 1087 else 2311
    have gd (p : ℕ) (hp : p ∈ P \ C) : 64 < p := by
      obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp
      apply gap p (pf hpP)
      have h2 := (hP p hpP).2
      have h17 := ne17 hpP
      simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hpC ⊢
      exact ⟨h2, hpC.1, hpC.2.1, hpC.2.2.1, hpC.2.2.2, h17⟩
    have eq := residual_eq (R := 65 / 64) hP E core (by decide +kernel)
    obtain ⟨p, hp, small, least⟩ := find_least (t := 600) (l := 3) hP E eq available ha
        (by omega) (by decide) (by decide) b
        (by intro j _; dsimp [b]; split <;> first | decide | (split <;> decide))
        (fun p hp ht k j hj hjk => cutoff_without (hP p (Finset.mem_sdiff.mp hp).1).1 ht hj hjk)
        (by decide +kernel)
    have subD : D ⊆ ({5,13,67} : Finset ℕ) := by decide
    have profile := least_shape hP E hp least (fun c hc hd => subD (available p hp c hc hd))
    have no67 {q : ℕ} (hq : q ∈ P \ C) : q ≠ 67 := fun heq => h67 (heq ▸ (Finset.mem_sdiff.mp hq).1)
    have listed := list_without (hP p (Finset.mem_sdiff.mp hp).1).1 (gd p hp) small (no67 hp) profile
    have supply (c : ℕ) (hc : c ∈ D) : ∃! q, q ∈ P \ C ∧ c ∣ q + 1 := by
      have subC : D ⊆ C := by decide
      have no : ∀ c ∈ D, ∀ p ∈ C, ¬ c ∣ p + 1 := by decide +kernel
      exact suppliers hP E ha4 he4 (subD hc) (core (subC hc)) (no c hc)
    have out := hA a e ha ha8 cop he he256 (P \ C)
        (fun q hq => ⟨(hP q (Finset.mem_sdiff.mp hq).1).1, gd q hq, no67 hq, blocked q hq⟩)
        supply ⟨p, listed, hp, least⟩ eq
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1
