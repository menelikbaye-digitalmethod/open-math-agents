import OMAStatements.S_oeis_a069269

/-!
# Proof of OEIS A069269

We prove that for all `1 ≤ k ≤ n`, the number of permutations of `Fin n` avoiding the classical
patterns `4231` and `42513` whose last ascent ends at `k` equals
`T (n - 1) (k - 1) = C(n - 1 + 2(k - 1), k - 1) * (n - k + 1) / (n + k - 1)`.

Overview:
1. Express `T n k` as the integer `Ttilde n k = C(n + 2k, k) - 2 * C(n + 2k, k - 1)` (with
   `Ttilde n (n + 1) = 0`) and prove the Catalan convolution
   `∑ p ≤ k, Ttilde (n - 1) p * catalan (k - p) = Ttilde n k`.
2. Count `231`-avoiding permutations of `Fin m` (`catalan m`) and those with `lastAscent = r`
   (`1` if `r = 1`, `catalan r - catalan (r - 1)` if `2 ≤ r ≤ m`) via a one-element tail
   contraction bijection.
3. Decompose `(4231, 42513)`-avoiding permutations of `Fin (n + 1)` at the maximum element `n`,
   sorting the tail descending to match `(τ, σ)` with `σ ∈ Av(231)`, then apply Abel summation.
-/

namespace OMA.A069269Proof

open Classical
open OMA.S_oeis_a069269

/-! ## Section 1: Binomial and Catalan identities -/

private def Ttilde (n k : ℕ) : ℤ :=
  (Nat.choose (n + 2 * k) k : ℤ) -
    2 * if k = 0 then 0 else (Nat.choose (n + 2 * k) (k - 1) : ℤ)

private lemma T_eq_Ttilde (n k : ℕ) : T n k = (Ttilde n k : ℚ) := by
  cases k with
  | zero =>
    simp [T, Ttilde]
    positivity
  | succ k =>
    have hch :
        Nat.choose (n + 2 * (k + 1)) (k + 1) * (k + 1) =
          Nat.choose (n + 2 * (k + 1)) k * (n + k + 2) := by
      have h := Nat.choose_succ_right_eq (n + 2 * (k + 1)) k
      rwa [show n + 2 * (k + 1) - k = n + k + 2 by omega] at h
    have hchQ :
        (Nat.choose (n + 2 * (k + 1)) (k + 1) : ℚ) * ((k : ℚ) + 1) =
          (Nat.choose (n + 2 * (k + 1)) k : ℚ) * ((n : ℚ) + k + 2) := by
      exact_mod_cast hch
    have hden : (n : ℚ) + ↑(k + 1) + 1 ≠ 0 := by positivity
    unfold T Ttilde
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    field_simp [hden]
    linear_combination -2 * hchQ

private lemma Ttilde_edge_zero (n : ℕ) : Ttilde n (n + 1) = 0 := by
  have h : (Ttilde n (n + 1) : ℚ) = 0 := by
    rw [← T_eq_Ttilde]
    unfold T
    push_cast
    ring
  exact_mod_cast h

private def Hsum (r k : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (k + 1), Nat.choose (r + 2 * p) p * catalan (k - p)

private lemma catalan_succ_mul (m : ℕ) :
    (m + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
  have h1 : (m + 1) * ((m + 2) * catalan (m + 1)) = (m + 1) * (2 * (2 * m + 1) * catalan m) := by
    calc
      (m + 1) * ((m + 2) * catalan (m + 1))
          = (m + 1) * Nat.centralBinom (m + 1) := by
            rw [succ_mul_catalan_eq_centralBinom (m + 1)]
      _ = 2 * (2 * m + 1) * Nat.centralBinom m := Nat.succ_mul_centralBinom_succ m
      _ = 2 * (2 * m + 1) * ((m + 1) * catalan m) := by
            rw [succ_mul_catalan_eq_centralBinom m]
      _ = (m + 1) * (2 * (2 * m + 1) * catalan m) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h1

private lemma Hsum_zero (k : ℕ) : Hsum 0 k = Nat.choose (2 * k + 1) k := by
  let G : ℕ → ℚ := fun p =>
    (p : ℚ) * (2 * (k : ℚ) - 2 * p + 1) / ((k : ℚ) + 1) *
      (Nat.centralBinom p : ℚ) * (catalan (k - p) : ℚ)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hstep : ∀ p ∈ Finset.range k,
      (Nat.centralBinom p : ℚ) * (catalan (k - p) : ℚ) = G (p + 1) - G p := by
    intro p hp
    rw [Finset.mem_range] at hp
    let m := k - p - 1
    have hkm : k - p = m + 1 := by omega
    have hkm1 : k - (p + 1) = m := by omega
    have hkq : (k : ℚ) = (p : ℚ) + (m : ℚ) + 1 := by
      have : k = p + m + 1 := by omega
      exact_mod_cast this
    have hcb :
        ((p : ℚ) + 1) * (Nat.centralBinom (p + 1) : ℚ) =
          2 * (2 * (p : ℚ) + 1) * (Nat.centralBinom p : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ p
    have hcat :
        ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) =
          2 * (2 * (m : ℚ) + 1) * (catalan m : ℚ) := by
      exact_mod_cast catalan_succ_mul m
    dsimp only [G]
    rw [hkm, hkm1]
    push_cast
    rw [hkq]
    have hden : (p : ℚ) + (m : ℚ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hden]
    linear_combination
      (2 * (p : ℚ) + 1) * (Nat.centralBinom p : ℚ) * hcat -
        (2 * (m : ℚ) + 1) * (catalan m : ℚ) * hcb
  have hsumQ : (Hsum 0 k : ℚ) = (Nat.choose (2 * k + 1) k : ℚ) := by
    unfold Hsum
    simp only [Nat.zero_add]
    push_cast
    have hcb_def : ∀ p, (Nat.choose (2 * p) p : ℚ) = (Nat.centralBinom p : ℚ) := fun _ => rfl
    simp_rw [hcb_def]
    rw [Finset.sum_range_succ (fun p => (Nat.centralBinom p : ℚ) * (catalan (k - p) : ℚ)) k]
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub G k]
    have hG0 : G 0 = 0 := by simp [G]
    have hGk : G k = (k : ℚ) / ((k : ℚ) + 1) * (Nat.centralBinom k : ℚ) := by
      dsimp only [G]
      rw [Nat.sub_self, catalan_zero]
      push_cast
      field_simp [hk1]
      ring
    rw [hG0, sub_zero, hGk, Nat.sub_self, catalan_zero, Nat.cast_one, mul_one]
    have hchoose :
        ((k : ℚ) + 1) * (Nat.choose (2 * k + 1) k : ℚ) =
          (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ) := by
      have h := Nat.choose_mul_succ_eq (2 * k) k
      rw [show 2 * k + 1 - k = k + 1 by omega] at h
      have hq :
          (Nat.centralBinom k : ℚ) * (2 * (k : ℚ) + 1) =
            (Nat.choose (2 * k + 1) k : ℚ) * ((k : ℚ) + 1) := by
        exact_mod_cast h
      linarith
    field_simp [hk1]
    linarith
  exact_mod_cast hsumQ

private lemma Hsum_succ_r (r k : ℕ) : Hsum (r + 1) (k + 1) = Hsum r (k + 1) + Hsum (r + 2) k := by
  unfold Hsum
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => arg 1; rw [Finset.sum_range_succ']
  simp only [mul_zero, Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, one_mul]
  have hterm : ∀ x ∈ Finset.range (k + 1),
      Nat.choose (r + 1 + 2 * (x + 1)) (x + 1) * catalan (k + 1 - (x + 1)) =
        Nat.choose (r + 2 * (x + 1)) (x + 1) * catalan (k + 1 - (x + 1)) +
          Nat.choose ((r + 2) + 2 * x) x * catalan (k - x) := by
    intro x _
    have h1 : r + 1 + 2 * (x + 1) = r + 2 * (x + 1) + 1 := by omega
    have h2 : r + 2 * (x + 1) = r + 2 + 2 * x := by omega
    have h3 : k + 1 - (x + 1) = k - x := by omega
    rw [h1, Nat.choose_succ_succ', Nat.add_mul, h2, h3]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  ring

private lemma Hsum_eq (r k : ℕ) : Hsum r k = Nat.choose (r + 1 + 2 * k) k := by
  induction k generalizing r with
  | zero =>
    simp [Hsum]
  | succ k ihk =>
    induction r with
    | zero =>
      simpa [Nat.zero_add, Nat.add_comm] using Hsum_zero (k + 1)
    | succ r ihr =>
      rw [Hsum_succ_r, ihr, ihk (r + 2)]
      have h1 : r + 1 + 1 + 2 * (k + 1) = (r + 1 + 2 * (k + 1)) + 1 := by omega
      have h2 : r + 2 + 1 + 2 * k = r + 1 + 2 * (k + 1) := by omega
      rw [h1, h2, Nat.choose_succ_succ']
      ring

private lemma Ttilde_conv (n k : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Finset.range (k + 1), Ttilde (n - 1) p * (catalan (k - p) : ℤ) = Ttilde n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  cases k with
  | zero =>
    simp [Ttilde]
  | succ k =>
    unfold Ttilde
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    have hfirst :
        ∑ p ∈ Finset.range (k + 1 + 1),
            (Nat.choose (m + 2 * p) p : ℤ) * (catalan (k + 1 - p) : ℤ) =
          (Nat.choose (m + 1 + 2 * (k + 1)) (k + 1) : ℤ) := by
      exact_mod_cast Hsum_eq m (k + 1)
    have hsecond :
        ∑ p ∈ Finset.range (k + 1 + 1),
            (2 * if p = 0 then (0 : ℤ) else (Nat.choose (m + 2 * p) (p - 1) : ℤ)) *
              (catalan (k + 1 - p) : ℤ) =
          2 * (Nat.choose (m + 1 + 2 * (k + 1)) k : ℤ) := by
      have hrew : ∀ p,
          (2 * if p = 0 then (0 : ℤ) else (Nat.choose (m + 2 * p) (p - 1) : ℤ)) *
              (catalan (k + 1 - p) : ℤ) =
            2 * ((if p = 0 then (0 : ℤ) else (Nat.choose (m + 2 * p) (p - 1) : ℤ)) *
              (catalan (k + 1 - p) : ℤ)) := fun p => by ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      have hshift :
          ∑ x ∈ Finset.range (k + 1),
              (Nat.choose (m + 2 * (x + 1)) x : ℤ) * (catalan (k + 1 - (x + 1)) : ℤ) =
            (Hsum (m + 2) k : ℤ) := by
        push_cast [Hsum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show m + 2 * (x + 1) = m + 2 + 2 * x by omega]
      rw [hshift, Hsum_eq (m + 2) k, show m + 2 + 1 + 2 * k = m + 1 + 2 * (k + 1) by omega]
    rw [hfirst, hsecond]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]

private lemma catalan_le_succ (m : ℕ) : catalan m ≤ catalan (m + 1) := by
  rw [catalan_succ]
  have hle := Finset.single_le_sum
    (f := fun i : Fin (m + 1) => catalan i * catalan (m - i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
  simpa using hle

/-! ## Section 2: Permutation utilities, pattern lemmas, and lastAscent -/

private noncomputable def permOfInj {N : ℕ} (f : Fin N → Fin N) (hf : Function.Injective f) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, rfl⟩)

@[simp]
private lemma permOfInj_apply {N : ℕ} (f : Fin N → Fin N) (hf : Function.Injective f) (i : Fin N) :
    permOfInj f hf i = f i :=
  rfl

private lemma fin_id_le_of_strictMono {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) :
    ∀ i : Fin m, i ≤ f i := by
  rintro ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < m := Nat.lt_of_succ_lt hi
    exact Nat.succ_le_of_lt
      (lt_of_le_of_lt (ih hi') (hf (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))))

private lemma fin_strictMono_eq_id {m : ℕ} (f : Fin m → Fin m) (hf : StrictMono f) : f = id := by
  let e : Equiv.Perm (Fin m) := permOfInj f hf.injective
  have he : ∀ i, e i = f i := fun _ => rfl
  have hsymm : StrictMono e.symm := fun a b hab => by
    by_contra h
    have h1 : e (e.symm b) ≤ e (e.symm a) := hf.monotone (not_lt.1 h)
    simp only [Equiv.apply_symm_apply] at h1
    exact not_le_of_gt hab h1
  funext i
  have h1 : i ≤ f i := fin_id_le_of_strictMono hf i
  have h2 : f i ≤ i := by
    have htmp := fin_id_le_of_strictMono hsymm (e i)
    rw [Equiv.symm_apply_apply, he] at htmp
    exact htmp
  exact le_antisymm h2 h1

private lemma contains_231_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Contains σ ![2, 3, 1] ↔
      ∃ a b c : Fin m, a < b ∧ b < c ∧ σ c < σ a ∧ σ a < σ b := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨f 0, f 1, f 2, hf (by decide), hf (by decide), ?_, ?_⟩
    · exact (hord 2 0).2 (by decide)
    · exact (hord 0 1).2 (by decide)
  · rintro ⟨a, b, c, hab, hbc, hca, hba⟩
    refine ⟨![a, b, c], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    · intro i j
      have ha : (σ a).val < (σ b).val := hba
      have hc : (σ c).val < (σ a).val := hca
      fin_cases i <;> fin_cases j <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

private lemma contains_4231_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Contains π ![4, 2, 3, 1] ↔
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ π d < π b ∧ π b < π c ∧ π c < π a := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · exact (hord 3 1).2 (by decide)
    · exact (hord 1 2).2 (by decide)
    · exact (hord 2 0).2 (by decide)
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hdb, hbc', hca⟩
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [-Fin.val_fin_lt, Fin.lt_def] at hij ⊢ <;> omega
    · intro i j
      have h1 : (π d).val < (π b).val := hdb
      have h2 : (π b).val < (π c).val := hbc'
      have h3 : (π c).val < (π a).val := hca
      fin_cases i <;> fin_cases j <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

private lemma contains_42513_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Contains π ![4, 2, 5, 1, 3] ↔
      ∃ a b c d e : Fin n, a < b ∧ b < c ∧ c < d ∧ d < e ∧
        π d < π b ∧ π b < π e ∧ π e < π a ∧ π a < π c := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨f 0, f 1, f 2, f 3, f 4,
      hf (by decide), hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_, ?_⟩
    · exact (hord 3 1).2 (by decide)
    · exact (hord 1 4).2 (by decide)
    · exact (hord 4 0).2 (by decide)
    · exact (hord 0 2).2 (by decide)
  · rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, hdb, hbe, hea, hac⟩
    refine ⟨![a, b, c, d, e], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [-Fin.val_fin_lt, Fin.lt_def] at hij ⊢ <;> omega
    · intro i j
      have h1 : (π d).val < (π b).val := hdb
      have h2 : (π b).val < (π e).val := hbe
      have h3 : (π e).val < (π a).val := hea
      have h4 : (π a).val < (π c).val := hac
      fin_cases i <;> fin_cases j <;> simp [-Fin.val_fin_lt, Fin.lt_def] <;> omega

private lemma lastAscent_ge_one {n : ℕ} (π : Equiv.Perm (Fin n)) : 1 ≤ lastAscent π :=
  le_max_left _ _

private lemma lastAscent_le_n {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) : lastAscent π ≤ n := by
  unfold lastAscent
  refine max_le hn ?_
  rw [Finset.sup_le_iff]
  intro i hi
  rw [Finset.mem_filter] at hi
  rcases hi.2 with ⟨j, hj, _⟩
  omega

private lemma lastAscent_le_iff {n : ℕ} (π : Equiv.Perm (Fin n)) {q : ℕ} (hq : 1 ≤ q) :
    lastAscent π ≤ q ↔ ∀ i j : Fin n, j.val = i.val + 1 → π i < π j → i.val + 2 ≤ q := by
  unfold lastAscent
  rw [max_le_iff, Finset.sup_le_iff]
  refine ⟨fun ⟨_, h⟩ i j hj hij => h i (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, hij⟩),
    fun h => ⟨hq, fun i hi => by
      rw [Finset.mem_filter] at hi
      rcases hi.2 with ⟨j, hj, hij⟩
      exact h i j hj hij⟩⟩

private lemma lastAscent_eq_one_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    lastAscent π = 1 ↔ ∀ i j : Fin n, j.val = i.val + 1 → π j < π i := by
  rw [show lastAscent π = 1 ↔ lastAscent π ≤ 1 from
    ⟨le_of_eq, fun h => le_antisymm h (lastAscent_ge_one π)⟩]
  rw [lastAscent_le_iff π le_rfl]
  constructor
  · intro h i j hj
    have hne : j ≠ i := fun hji => by subst hji; omega
    exact lt_of_le_of_ne (not_lt.1 fun hij => by have := h i j hj hij; omega)
      (fun heq => hne (π.injective heq))
  · intro h i j hj hij
    exact absurd (lt_trans hij (h i j hj)) (lt_irrefl _)

private lemma lastAscent_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n)) {q : ℕ} (hq : 2 ≤ q) :
    lastAscent π = q ↔
      lastAscent π ≤ q ∧ ∃ i j : Fin n, i.val + 2 = q ∧ j.val = i.val + 1 ∧ π i < π j := by
  constructor
  · intro heq
    refine ⟨heq.le, ?_⟩
    let S := (Finset.univ : Finset (Fin n)).filter fun i =>
      ∃ j : Fin n, j.val = i.val + 1 ∧ π i < π j
    have hsup : S.sup (fun i => i.val + 2) = q := by
      have hm : max 1 (S.sup fun i => i.val + 2) = q := heq
      omega
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty, Finset.sup_empty, Nat.bot_eq_zero] at hsup
      omega
    obtain ⟨i, hiS, hieq⟩ := Finset.exists_mem_eq_sup S hne (fun i => i.val + 2)
    rw [Finset.mem_filter] at hiS
    rcases hiS.2 with ⟨j, hj, hij⟩
    exact ⟨i, j, hieq.symm.trans hsup, hj, hij⟩
  · rintro ⟨hle, i, j, hiq, hj, hij⟩
    refine le_antisymm hle ?_
    unfold lastAscent
    refine le_trans ?_ (le_max_right _ _)
    rw [← hiq]
    exact Finset.le_sup (f := fun x : Fin n => x.val + 2)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, hij⟩)

private lemma decreasing_tail_of_lastAscent_le {n : ℕ} (π : Equiv.Perm (Fin n)) {p : ℕ}
    (hp : lastAscent π ≤ p + 1) : ∀ {i₁ i₂ : Fin n}, p ≤ i₁.val → i₁ < i₂ → π i₂ < π i₁ := by
  rintro ⟨i₁, h1⟩ ⟨i₂, h2⟩ hp1 h12
  dsimp only at hp1
  have hd : ∃ d, i₂ = i₁ + d + 1 := ⟨i₂ - i₁ - 1, by have h12' : i₁ < i₂ := h12; omega⟩
  rcases hd with ⟨d, rfl⟩
  induction d with
  | zero =>
    have hnot : ¬ π ⟨i₁, h1⟩ < π ⟨i₁ + 0 + 1, h2⟩ := by
      intro hlt
      have hbad := (lastAscent_le_iff π (Nat.succ_pos p)).1 hp ⟨i₁, h1⟩ ⟨i₁ + 0 + 1, h2⟩
        (by simp) hlt
      dsimp only at hbad
      omega
    have hne : (⟨i₁ + 0 + 1, h2⟩ : Fin n) ≠ ⟨i₁, h1⟩ := by simp [Fin.ext_iff]
    exact lt_of_le_of_ne (not_lt.1 hnot) (fun heq => hne (π.injective heq))
  | succ d ih =>
    have hm : i₁ + d + 1 < n := by omega
    have hleft : π ⟨i₁ + d + 1, hm⟩ < π ⟨i₁, h1⟩ := ih hm (Fin.mk_lt_mk.2 (by omega))
    have hnot : ¬ π ⟨i₁ + d + 1, hm⟩ < π ⟨i₁ + (d + 1) + 1, h2⟩ := by
      intro hlt
      have hbad := (lastAscent_le_iff π (Nat.succ_pos p)).1 hp
        ⟨i₁ + d + 1, hm⟩ ⟨i₁ + (d + 1) + 1, h2⟩ (by simp; omega) hlt
      dsimp only at hbad
      omega
    have hne : (⟨i₁ + (d + 1) + 1, h2⟩ : Fin n) ≠ ⟨i₁ + d + 1, hm⟩ := by
      simp [Fin.ext_iff]
    have hright : π ⟨i₁ + (d + 1) + 1, h2⟩ < π ⟨i₁ + d + 1, hm⟩ :=
      lt_of_le_of_ne (not_lt.1 hnot) (fun heq => hne (π.injective heq))
    exact lt_trans hright hleft

private lemma lastAscent_le_of_decreasing_tail {n : ℕ} (π : Equiv.Perm (Fin n)) {p : ℕ}
    (h : ∀ {i₁ i₂ : Fin n}, p ≤ i₁.val → i₁ < i₂ → π i₂ < π i₁) :
    lastAscent π ≤ p + 1 := by
  rw [lastAscent_le_iff π (Nat.succ_pos p)]
  intro i j hj hij
  by_contra hbad
  have hpi : p ≤ i.val := by omega
  have hlt : i < j := Fin.mk_lt_mk.2 (by omega)
  exact absurd (lt_trans hij (h hpi hlt)) (lt_irrefl _)

/-! ## Section 3: Av(231) and last ascent statistics -/

private noncomputable def av231 (m : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun σ => ¬ Contains σ ![2, 3, 1]

private noncomputable def count231 (m r : ℕ) : ℕ :=
  ((av231 m).filter fun σ => lastAscent σ = r).card

private lemma mem_av231_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    σ ∈ av231 m ↔ ¬ Contains σ ![2, 3, 1] := by
  simp [av231]

private noncomputable def av231At (m : ℕ) (p : Fin (m + 1)) : Finset (Equiv.Perm (Fin (m + 1))) :=
  (av231 (m + 1)).filter fun σ => σ p = ⟨m, Nat.lt_succ_self m⟩

private lemma av231_split_bounds {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ ∈ av231 (m + 1))
    {p : Fin (m + 1)} (hp : σ p = ⟨m, Nat.lt_succ_self m⟩) :
    (∀ i j : Fin (m + 1), i < p → p < j → σ i < σ j) ∧
    (∀ i : Fin (m + 1), i < p → (σ i).val < p.val) ∧
    (∀ j : Fin (m + 1), p < j → p.val ≤ (σ j).val ∧ (σ j).val < m) := by
  have hpval : (σ p).val = m := by rw [hp]
  have hlt : ∀ i j : Fin (m + 1), i < p → p < j → σ i < σ j := by
    intro i j hip hpj
    by_contra hle
    have hne : j ≠ i := fun h => by subst h; omega
    have hji : σ j < σ i := lt_of_le_of_ne (not_lt.1 hle) (fun heq => hne (σ.injective heq))
    have hip' : σ i < σ p := by
      have hnep : i ≠ p := ne_of_lt hip
      have hltp : (σ i).val < m :=
        lt_of_le_of_ne (Nat.le_of_lt_succ (σ i).isLt) fun h =>
          hnep (σ.injective (Fin.ext (by rw [hpval]; exact h)))
      rw [Fin.lt_def, hpval]
      exact hltp
    exact (mem_av231_iff σ).1 hσ ((contains_231_iff σ).2 ⟨i, p, j, hip, hpj, hji, hip'⟩)
  have hleft : ∀ i : Fin (m + 1), i < p → (σ i).val < p.val := by
    intro i hip
    let S : Finset ℕ := Finset.image
      (fun t : Fin (m - p.val) => (σ ⟨p.val + 1 + t.val, by omega⟩).val) Finset.univ
    have hcardS : S.card = m - p.val := by
      rw [Finset.card_image_of_injective, Finset.card_fin]
      intro t₁ t₂ ht
      have heq : (⟨p.val + 1 + t₁.val, by omega⟩ : Fin (m + 1)) = ⟨p.val + 1 + t₂.val, by omega⟩ :=
        σ.injective (Fin.ext ht)
      exact Fin.ext (by simp [Fin.ext_iff] at heq; omega)
    have hsub : S ⊆ Finset.Ico ((σ i).val + 1) m := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨t, _, rfl⟩
      have htj : p < ⟨p.val + 1 + t.val, by omega⟩ := Fin.mk_lt_mk.2 (by omega)
      have h1 : (σ i).val < (σ ⟨p.val + 1 + t.val, by omega⟩).val := hlt i _ hip htj
      have hnep : (⟨p.val + 1 + t.val, by omega⟩ : Fin (m + 1)) ≠ p := ne_of_gt htj
      have h2 : (σ ⟨p.val + 1 + t.val, by omega⟩).val < m :=
        lt_of_le_of_ne (Nat.le_of_lt_succ (σ _).isLt) fun h =>
          hnep (σ.injective (Fin.ext (by rw [hpval]; exact h)))
      exact Finset.mem_Ico.2 ⟨by omega, h2⟩
    have hle := Finset.card_le_card hsub
    rw [hcardS, Nat.card_Ico] at hle
    have hnep : i ≠ p := ne_of_lt hip
    have him : (σ i).val < m :=
      lt_of_le_of_ne (Nat.le_of_lt_succ (σ i).isLt) fun h =>
        hnep (σ.injective (Fin.ext (by rw [hpval]; exact h)))
    have hp_le : p.val ≤ m := Nat.le_of_lt_succ p.isLt
    omega
  have hright : ∀ j : Fin (m + 1), p < j → p.val ≤ (σ j).val ∧ (σ j).val < m := by
    intro j hpj
    have hnep : j ≠ p := ne_of_gt hpj
    have hjm : (σ j).val < m :=
      lt_of_le_of_ne (Nat.le_of_lt_succ (σ j).isLt) fun h =>
        hnep (σ.injective (Fin.ext (by rw [hpval]; exact h)))
    refine ⟨?_, hjm⟩
    let S : Finset ℕ := Finset.image
      (fun t : Fin p.val => (σ ⟨t.val, by omega⟩).val) Finset.univ
    have hcardS : S.card = p.val := by
      rw [Finset.card_image_of_injective, Finset.card_fin]
      intro t₁ t₂ ht
      have heq : (⟨t₁.val, by omega⟩ : Fin (m + 1)) = ⟨t₂.val, by omega⟩ :=
        σ.injective (Fin.ext ht)
      exact Fin.ext (by simpa [Fin.ext_iff] using heq)
    have hsub : S ⊆ Finset.range (σ j).val := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨t, _, rfl⟩
      have hti : (⟨t.val, by omega⟩ : Fin (m + 1)) < p := Fin.mk_lt_mk.2 t.isLt
      exact Finset.mem_range.2 (hlt _ j hti hpj)
    have hle := Finset.card_le_card hsub
    rw [hcardS, Finset.card_range] at hle
    exact hle
  exact ⟨hlt, hleft, hright⟩

private noncomputable def av231AtEquiv (m : ℕ) (p : Fin (m + 1)) :
    ↥(av231At m p) ≃ ↥(av231 p.val) × ↥(av231 (m - p.val)) where
  toFun s :=
    let σ := s.1
    have hs : σ ∈ av231 (m + 1) ∧ σ p = ⟨m, Nat.lt_succ_self m⟩ := by
      simpa [av231At] using s.2
    have hb := av231_split_bounds σ hs.1 hs.2
    let σL : Equiv.Perm (Fin p.val) :=
      permOfInj (fun i => ⟨(σ ⟨i.val, by omega⟩).val, hb.2.1 _ (Fin.mk_lt_mk.2 i.isLt)⟩)
        fun i₁ i₂ h => by
          have heq : (⟨i₁.val, by omega⟩ : Fin (m + 1)) = ⟨i₂.val, by omega⟩ :=
            σ.injective (Fin.ext (by simpa [Fin.ext_iff] using h))
          exact Fin.ext (by simpa [Fin.ext_iff] using heq)
    let σR : Equiv.Perm (Fin (m - p.val)) :=
      permOfInj
        (fun j =>
          let j' : Fin (m + 1) := ⟨p.val + 1 + j.val, by omega⟩
          have hj' := hb.2.2 j' (Fin.mk_lt_mk.2 (by omega))
          ⟨(σ j').val - p.val, by omega⟩)
        fun j₁ j₂ h => by
          have h1 := (hb.2.2 ⟨p.val + 1 + j₁.val, by omega⟩ (Fin.mk_lt_mk.2 (by omega))).1
          have h2 := (hb.2.2 ⟨p.val + 1 + j₂.val, by omega⟩ (Fin.mk_lt_mk.2 (by omega))).1
          have hval :
              (σ ⟨p.val + 1 + j₁.val, by omega⟩).val =
                (σ ⟨p.val + 1 + j₂.val, by omega⟩).val := by
            have h' := congrArg Fin.val h
            dsimp only at h'
            omega
          have heq : (⟨p.val + 1 + j₁.val, by omega⟩ : Fin (m + 1)) =
              ⟨p.val + 1 + j₂.val, by omega⟩ := σ.injective (Fin.ext hval)
          have heqv : p.val + 1 + j₁.val = p.val + 1 + j₂.val := congrArg Fin.val heq
          exact Fin.ext (by omega)
    have hσL : σL ∈ av231 p.val := (mem_av231_iff σL).2 fun hc => by
      rcases (contains_231_iff σL).1 hc with ⟨a, b, c, hab, hbc, hca, hba⟩
      exact (mem_av231_iff σ).1 hs.1 ((contains_231_iff σ).2
        ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩, hab, hbc, hca, hba⟩)
    have hσR : σR ∈ av231 (m - p.val) := (mem_av231_iff σR).2 fun hc => by
      rcases (contains_231_iff σR).1 hc with ⟨a, b, c, hab, hbc, hca, hba⟩
      have ha := (hb.2.2 ⟨p.val + 1 + a.val, by omega⟩ (Fin.mk_lt_mk.2 (by omega))).1
      have hbv := (hb.2.2 ⟨p.val + 1 + b.val, by omega⟩ (Fin.mk_lt_mk.2 (by omega))).1
      have hcv := (hb.2.2 ⟨p.val + 1 + c.val, by omega⟩ (Fin.mk_lt_mk.2 (by omega))).1
      have hca_val : (σ ⟨p.val + 1 + c.val, by omega⟩).val - p.val <
          (σ ⟨p.val + 1 + a.val, by omega⟩).val - p.val := hca
      have hba_val : (σ ⟨p.val + 1 + a.val, by omega⟩).val - p.val <
          (σ ⟨p.val + 1 + b.val, by omega⟩).val - p.val := hba
      exact (mem_av231_iff σ).1 hs.1 ((contains_231_iff σ).2
        ⟨⟨p.val + 1 + a.val, by omega⟩, ⟨p.val + 1 + b.val, by omega⟩,
          ⟨p.val + 1 + c.val, by omega⟩,
          Fin.mk_lt_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega),
          Fin.lt_def.2 (by omega),
          Fin.lt_def.2 (by omega)⟩)
    (⟨σL, hσL⟩, ⟨σR, hσR⟩)
  invFun pair :=
    let σL := pair.1.1
    let hσL := pair.1.2
    let σR := pair.2.1
    let hσR := pair.2.2
    let f : Fin (m + 1) → Fin (m + 1) := fun i =>
      if h1 : i.val < p.val then ⟨(σL ⟨i.val, h1⟩).val, by omega⟩
      else if h2 : i.val = p.val then ⟨m, Nat.lt_succ_self m⟩
      else ⟨p.val + (σR ⟨i.val - p.val - 1, by omega⟩).val, by omega⟩
    have hf_lt : ∀ (i : Fin (m + 1)) (h : i.val < p.val),
        f i = ⟨(σL ⟨i.val, h⟩).val, by omega⟩ := fun i h => by
      dsimp only [f]; rw [dif_pos h]
    have hf_eq : ∀ (i : Fin (m + 1)), i.val = p.val →
        f i = ⟨m, Nat.lt_succ_self m⟩ := fun i h => by
      dsimp only [f]; rw [dif_neg (by omega), dif_pos h]
    have hf_gt : ∀ (i : Fin (m + 1)) (h1 : ¬ i.val < p.val) (h2 : i.val ≠ p.val),
        f i = ⟨p.val + (σR ⟨i.val - p.val - 1, by omega⟩).val, by omega⟩ := fun i h1 h2 => by
      dsimp only [f]; rw [dif_neg h1, dif_neg h2]
    have hf : Function.Injective f := by
      intro i₁ i₂ heq
      by_cases h1 : i₁.val < p.val <;> by_cases h2 : i₂.val < p.val
      · rw [hf_lt i₁ h1, hf_lt i₂ h2] at heq
        have hveq := Fin.ext_iff.1 heq; dsimp only at hveq
        have hL : σL ⟨i₁.val, h1⟩ = σL ⟨i₂.val, h2⟩ := Fin.ext hveq
        exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (σL.injective hL))
      · rw [hf_lt i₁ h1] at heq
        have hlt := (σL ⟨i₁.val, h1⟩).isLt
        by_cases h2' : i₂.val = p.val
        · rw [hf_eq i₂ h2'] at heq
          have hveq := Fin.ext_iff.1 heq; dsimp only at hveq; omega
        · rw [hf_gt i₂ h2 h2'] at heq
          have hveq := Fin.ext_iff.1 heq; dsimp only at hveq; omega
      · rw [hf_lt i₂ h2] at heq
        have hlt := (σL ⟨i₂.val, h2⟩).isLt
        by_cases h1' : i₁.val = p.val
        · rw [hf_eq i₁ h1'] at heq
          have hveq := Fin.ext_iff.1 heq; dsimp only at hveq; omega
        · rw [hf_gt i₁ h1 h1'] at heq
          have hveq := Fin.ext_iff.1 heq; dsimp only at hveq; omega
      · by_cases h1' : i₁.val = p.val <;> by_cases h2' : i₂.val = p.val
        · exact Fin.ext (by omega)
        · rw [hf_eq i₁ h1', hf_gt i₂ h2 h2'] at heq
          have hlt := (σR ⟨i₂.val - p.val - 1, by omega⟩).isLt
          have hveq := Fin.ext_iff.1 heq; dsimp only at hveq; omega
        · rw [hf_gt i₁ h1 h1', hf_eq i₂ h2'] at heq
          have hlt := (σR ⟨i₁.val - p.val - 1, by omega⟩).isLt
          have hveq := Fin.ext_iff.1 heq; dsimp only at hveq; omega
        · rw [hf_gt i₁ h1 h1', hf_gt i₂ h2 h2'] at heq
          have hveq := Fin.ext_iff.1 heq; dsimp only at hveq
          have hR : σR ⟨i₁.val - p.val - 1, by omega⟩ = σR ⟨i₂.val - p.val - 1, by omega⟩ :=
            Fin.ext (by omega)
          have hReq : i₁.val - p.val - 1 = i₂.val - p.val - 1 :=
            congrArg Fin.val (σR.injective hR)
          exact Fin.ext (by omega)
    let σ := permOfInj f hf
    have hp : σ p = ⟨m, Nat.lt_succ_self m⟩ := by
      simp [σ, f]
    have hσ : σ ∈ av231 (m + 1) := (mem_av231_iff σ).2 fun hc => by
      rcases (contains_231_iff σ).1 hc with ⟨a, b, c, hab, hbc, hca, hba⟩
      have ha : a.val < b.val := hab
      have hb : b.val < c.val := hbc
      by_cases hap : a.val < p.val
      · by_cases hbp : b.val < p.val
        · by_cases hcp : c.val < p.val
          · apply (mem_av231_iff σL).1 hσL
            refine (contains_231_iff σL).2 ⟨⟨a.val, hap⟩, ⟨b.val, hbp⟩, ⟨c.val, hcp⟩,
              Fin.mk_lt_mk.2 ha, Fin.mk_lt_mk.2 hb, ?_, ?_⟩
            · simp only [σ, permOfInj_apply, f, dif_pos hap, dif_pos hcp,
                Fin.lt_def] at hca ⊢
              exact hca
            · simp only [σ, permOfInj_apply, f, dif_pos hap, dif_pos hbp, Fin.lt_def] at hba ⊢
              exact hba
          · have hlt_a : (σ a).val < p.val := by
              dsimp only [σ, permOfInj_apply, f]; rw [dif_pos hap]; exact (σL _).isLt
            have hge_c : p.val ≤ (σ c).val := by
              dsimp only [σ, permOfInj_apply, f]
              rw [dif_neg hcp]
              have hp_le : p.val ≤ m := Nat.le_of_lt_succ p.isLt
              split_ifs <;> dsimp only <;> omega
            have : (σ c).val < (σ a).val := hca
            omega
        · have hlt_a : (σ a).val < p.val := by
            dsimp only [σ, permOfInj_apply, f]; rw [dif_pos hap]; exact (σL _).isLt
          have hcnot : ¬ c.val < p.val := by omega
          have hcneq : c.val ≠ p.val := by omega
          have hge_c : p.val ≤ (σ c).val := by
            dsimp only [σ, permOfInj_apply, f]
            rw [dif_neg hcnot, dif_neg hcneq]
            dsimp only
            omega
          have : (σ c).val < (σ a).val := hca
          omega
      · by_cases ha_eq : a.val = p.val
        · have h_a : (σ a).val = m := by
            dsimp only [σ, permOfInj_apply, f]; rw [dif_neg hap, dif_pos ha_eq]
          have hb_lt : (σ b).val < m := by
            have hbn : ¬ b.val < p.val := by omega
            have hbne : b.val ≠ p.val := by omega
            simp only [σ, permOfInj_apply, f, dif_neg hbn, dif_neg hbne]
            have := (σR ⟨b.val - p.val - 1, by omega⟩).isLt
            omega
          have : (σ a).val < (σ b).val := hba
          omega
        · have hbnot : ¬ b.val < p.val := by omega
          have hbne : b.val ≠ p.val := by omega
          have hcnot : ¬ c.val < p.val := by omega
          have hcne : c.val ≠ p.val := by omega
          apply (mem_av231_iff σR).1 hσR
          refine (contains_231_iff σR).2
            ⟨⟨a.val - p.val - 1, by omega⟩, ⟨b.val - p.val - 1, by omega⟩,
              ⟨c.val - p.val - 1, by omega⟩, Fin.mk_lt_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega),
              ?_, ?_⟩
          · simp only [σ, permOfInj_apply, f, dif_neg hap, dif_neg ha_eq, dif_neg hcnot,
              dif_neg hcne, Fin.lt_def] at hca ⊢
            omega
          · simp only [σ, permOfInj_apply, f, dif_neg hap, dif_neg ha_eq, dif_neg hbnot,
              dif_neg hbne, Fin.lt_def] at hba ⊢
            omega
    ⟨σ, Finset.mem_filter.2 ⟨hσ, hp⟩⟩
  left_inv s := by
    rcases s with ⟨σ, hs⟩
    have hs' : σ ∈ av231 (m + 1) ∧ σ p = ⟨m, Nat.lt_succ_self m⟩ := by
      simpa [av231At] using hs
    have hb := av231_split_bounds σ hs'.1 hs'.2
    ext i
    simp only [permOfInj_apply]
    split_ifs with h1 h2
    · rfl
    · have hi : i = p := Fin.ext h2
      rw [hi, hs'.2]
    · have hge := (hb.2.2 i (Fin.lt_def.2 (by omega))).1
      have hi_rw : (⟨p.val + 1 + (i.val - p.val - 1), by omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (by dsimp only; omega)
      have hsub :
          (σ ⟨p.val + 1 + (i.val - p.val - 1), by omega⟩).val = (σ i).val :=
        congrArg (fun x => (σ x).val) hi_rw
      change p.val + ((σ ⟨p.val + 1 + (i.val - p.val - 1), by omega⟩).val - p.val) = (σ i).val
      omega
  right_inv pair := by
    rcases pair with ⟨⟨σL, hσL⟩, ⟨σR, hσR⟩⟩
    apply Prod.ext
    · ext i
      have hi : (i.val : ℕ) < p.val := i.isLt
      simp only [permOfInj_apply]
      rw [dif_pos hi]
    · ext j
      have hj1 : ¬ p.val + 1 + j.val < p.val := by omega
      have hj2 : p.val + 1 + j.val ≠ p.val := by omega
      simp only [permOfInj_apply]
      rw [dif_neg hj1, dif_neg hj2]
      dsimp only
      have harg : (⟨p.val + 1 + j.val - p.val - 1, by omega⟩ : Fin (m - p.val)) = j :=
        Fin.ext (by dsimp only; omega)
      rw [harg, Nat.add_sub_cancel_left]

private lemma av231_card (m : ℕ) : (av231 m).card = catalan m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      simp [av231, catalan_zero, contains_231_iff]
    | succ m =>
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := av231 (m + 1)) (t := (Finset.univ : Finset (Fin (m + 1))))
        (f := fun σ => σ⁻¹ ⟨m, Nat.lt_succ_self m⟩)
        (fun _ _ => Finset.mem_univ _)
      rw [hpart, catalan_succ]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hfib :
          (av231 (m + 1)).filter (fun σ => σ⁻¹ ⟨m, Nat.lt_succ_self m⟩ = p) = av231At m p := by
        ext σ
        simp only [Finset.mem_filter, av231At]
        refine and_congr_right fun _ => ?_
        constructor <;> intro h
        · calc σ p = σ (σ⁻¹ ⟨m, Nat.lt_succ_self m⟩) := by rw [h]
            _ = ⟨m, Nat.lt_succ_self m⟩ := σ.apply_symm_apply _
        · calc σ⁻¹ ⟨m, Nat.lt_succ_self m⟩ = σ⁻¹ (σ p) := by rw [h]
            _ = p := σ.symm_apply_apply p
      rw [hfib]
      have hcard := Fintype.card_congr (av231AtEquiv m p)
      simp only [Fintype.card_coe, Fintype.card_prod] at hcard
      rw [hcard, ih p.val p.isLt, ih (m - p.val) (by omega)]

private lemma count231_one_one : count231 1 1 = 1 := by
  have heq : (av231 1).filter (fun σ => lastAscent σ = 1) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, iff_true, mem_av231_iff]
    refine ⟨fun hc => ?_, ?_⟩
    · rcases (contains_231_iff σ).1 hc with ⟨a, b, _, hab, _⟩
      omega
    · rw [lastAscent_eq_one_iff]
      intro i j hj
      omega
  simp [count231, heq]

private lemma count231_succ_eq {m r : ℕ} (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    count231 (m + 1) r = count231 m r := by
  let S₁ := (av231 (m + 1)).filter fun σ => lastAscent σ = r
  let S₀ := (av231 m).filter fun τ => lastAscent τ = r
  have hlast_pred : ∀ σ ∈ S₁,
      (σ ⟨m - 1, by omega⟩).val = (σ ⟨m, Nat.lt_succ_self m⟩).val + 1 := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hle : lastAscent σ ≤ m := hσ.2.le.trans hrm
    have hnot : ¬ σ ⟨m - 1, by omega⟩ < σ ⟨m, Nat.lt_succ_self m⟩ := by
      intro hlt
      have hbad := (lastAscent_le_iff σ hm).1 hle ⟨m - 1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩
        (by simp; omega) hlt
      dsimp only at hbad
      omega
    have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨m - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hvm : (σ ⟨m, Nat.lt_succ_self m⟩).val < (σ ⟨m - 1, by omega⟩).val :=
      lt_of_le_of_ne (not_lt.1 hnot) (fun heq => hne (σ.injective (Fin.ext heq)))
    by_contra hneq
    have hgap : (σ ⟨m, Nat.lt_succ_self m⟩).val + 1 < (σ ⟨m - 1, by omega⟩).val := by omega
    let w : Fin (m + 1) := ⟨(σ ⟨m, Nat.lt_succ_self m⟩).val + 1, by omega⟩
    let j : Fin (m + 1) := σ⁻¹ w
    have hj : σ j = w := σ.apply_symm_apply w
    have hj_ne_m : j.val ≠ m := fun h => by
      have : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext h
      rw [this] at hj
      have := congrArg Fin.val hj
      dsimp only [w] at this
      omega
    have hj_ne_m1 : j.val ≠ m - 1 := fun h => by
      have : j = ⟨m - 1, by omega⟩ := Fin.ext h
      rw [this] at hj
      have := congrArg Fin.val hj
      dsimp only [w] at this
      omega
    have hj_lt_m1 : j.val < m - 1 := by
      have := j.isLt
      omega
    have hlt_j : j < ⟨m - 1, by omega⟩ := Fin.lt_def.2 (by dsimp only; exact hj_lt_m1)
    have hlt_m1 : (⟨m - 1, by omega⟩ : Fin (m + 1)) < ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.mk_lt_mk.2 (by omega)
    have h1 : σ ⟨m, Nat.lt_succ_self m⟩ < σ j := by rw [hj]; exact Fin.mk_lt_mk.2 (by dsimp [w]; omega)
    have h2 : σ j < σ ⟨m - 1, by omega⟩ := by rw [hj]; exact Fin.mk_lt_mk.2 (by dsimp [w]; omega)
    exact (mem_av231_iff σ).1 hσ.1 ((contains_231_iff σ).2 ⟨j, _, _, hlt_j, hlt_m1, h1, h2⟩)
  have contract_lt_iff : ∀ σ (hσ : σ ∈ S₁), ∀ i₁ i₂ : Fin m,
      let v := (σ ⟨m, Nat.lt_succ_self m⟩).val
      let f : Fin m → Fin m := fun i =>
        if h1 : (σ ⟨i.val, by omega⟩).val < v then ⟨(σ ⟨i.val, by omega⟩).val, by
          have := hlast_pred σ hσ; have := (σ ⟨m - 1, by omega⟩).isLt; omega⟩
        else ⟨(σ ⟨i.val, by omega⟩).val - 1, by
          have := (σ ⟨i.val, by omega⟩).isLt; omega⟩
      (f i₁ < f i₂ ↔ σ ⟨i₁.val, by omega⟩ < σ ⟨i₂.val, by omega⟩) := by
    intro σ hσ i₁ i₂ v f
    have hne1 : (σ ⟨i₁.val, by omega⟩).val ≠ v := fun h => by
      have heq : i₁.val = m := congrArg Fin.val (σ.injective (Fin.ext h))
      have := i₁.isLt
      omega
    have hne2 : (σ ⟨i₂.val, by omega⟩).val ≠ v := fun h => by
      have heq : i₂.val = m := congrArg Fin.val (σ.injective (Fin.ext h))
      have := i₂.isLt
      omega
    dsimp only [f]
    rw [Fin.lt_def, Fin.lt_def]
    have hlt1 := (σ ⟨i₁.val, by omega⟩).isLt
    have hlt2 := (σ ⟨i₂.val, by omega⟩).isLt
    split_ifs <;> dsimp only <;> omega
  let e : ↥S₁ ≃ ↥S₀ :=
    { toFun := fun s =>
        let σ := s.1
        have hs := s.2
        have hpred := hlast_pred σ hs
        let v := (σ ⟨m, Nat.lt_succ_self m⟩).val
        have hv : v < m := by
          have := (σ ⟨m - 1, by omega⟩).isLt
          omega
        let f : Fin m → Fin m := fun i =>
          if h1 : (σ ⟨i.val, by omega⟩).val < v then ⟨(σ ⟨i.val, by omega⟩).val, lt_trans h1 hv⟩
          else ⟨(σ ⟨i.val, by omega⟩).val - 1, by
            have := (σ ⟨i.val, by omega⟩).isLt; omega⟩
        have hf : Function.Injective f := by
          intro i₁ i₂ h
          have hlt := contract_lt_iff σ hs i₁ i₂
          by_contra hne
          rcases lt_or_gt_of_ne (fun hval : (σ ⟨i₁.val, by omega⟩) = σ ⟨i₂.val, by omega⟩ =>
            hne (Fin.ext (by have := congrArg Fin.val (σ.injective hval); exact this))) with h1 | h2
          · have hlt1 : f i₁ < f i₂ := hlt.2 h1
            rw [h] at hlt1
            exact lt_irrefl _ hlt1
          · have hlt2 : f i₂ < f i₁ := (contract_lt_iff σ hs i₂ i₁).2 h2
            rw [h] at hlt2
            exact lt_irrefl _ hlt2
        let τ := permOfInj f hf
        have hτ231 : τ ∈ av231 m := (mem_av231_iff τ).2 fun hc => by
          rcases (contains_231_iff τ).1 hc with ⟨a, b, c, hab, hbc, hca, hba⟩
          have hσ1 := (Finset.mem_filter.1 hs).1
          exact (mem_av231_iff σ).1 hσ1 ((contains_231_iff σ).2
            ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩,
              hab, hbc, (contract_lt_iff σ hs c a).1 hca, (contract_lt_iff σ hs a b).1 hba⟩)
        have hτr : lastAscent τ = r := by
          have hσr := (Finset.mem_filter.1 hs).2
          by_cases hr_one : r = 1
          · subst hr_one
            rw [lastAscent_eq_one_iff] at hσr ⊢
            intro i j hj
            exact (contract_lt_iff σ hs j i).2 (hσr ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa))
          · have hr2 : 2 ≤ r := by omega
            have hσeq := (lastAscent_eq_iff σ hr2).1 hσr
            rw [lastAscent_eq_iff τ hr2]
            refine ⟨?_, ?_⟩
            · rw [lastAscent_le_iff τ hr1]
              intro i j hj hij
              have h1 := (contract_lt_iff σ hs i j).1 hij
              exact (lastAscent_le_iff σ hr1).1 hσeq.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
                (by simpa) h1
            · rcases hσeq.2 with ⟨i, j, hiq, hj, hij⟩
              have him : i.val < m := by omega
              have hjm : j.val < m := by omega
              exact ⟨⟨i.val, him⟩, ⟨j.val, hjm⟩, hiq, hj, (contract_lt_iff σ hs _ _).2 hij⟩
        ⟨τ, Finset.mem_filter.2 ⟨hτ231, hτr⟩⟩
      invFun := fun t =>
        let τ := t.1
        have ht := t.2
        let v := (τ ⟨m - 1, by omega⟩).val
        have hv : v < m := (τ ⟨m - 1, by omega⟩).isLt
        let g : Fin (m + 1) → Fin (m + 1) := fun i =>
          if hi : i.val < m then
            if (τ ⟨i.val, hi⟩).val < v then ⟨(τ ⟨i.val, hi⟩).val, by omega⟩
            else ⟨(τ ⟨i.val, hi⟩).val + 1, by omega⟩
          else ⟨v, by omega⟩
        have hg : Function.Injective g := by
          intro i₁ i₂ heq
          dsimp only [g] at heq
          by_cases h1 : i₁.val < m <;> by_cases h3 : i₂.val < m
          · rw [dif_pos h1, dif_pos h3] at heq
            split_ifs at heq with h2 h4
            · have hveq := Fin.ext_iff.1 heq
              dsimp only at hveq
              have hτ : τ ⟨i₁.val, h1⟩ = τ ⟨i₂.val, h3⟩ := Fin.ext hveq
              exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (τ.injective hτ))
            · exfalso
              have hveq := Fin.ext_iff.1 heq
              dsimp only at hveq
              omega
            · exfalso
              have hveq := Fin.ext_iff.1 heq
              dsimp only at hveq
              omega
            · have hveq := Fin.ext_iff.1 heq
              dsimp only at hveq
              have hτ : τ ⟨i₁.val, h1⟩ = τ ⟨i₂.val, h3⟩ := Fin.ext (by omega)
              exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (τ.injective hτ))
          · rw [dif_pos h1, dif_neg h3] at heq
            split_ifs at heq <;> (exfalso; have hveq := Fin.ext_iff.1 heq; dsimp only at hveq; omega)
          · rw [dif_neg h1, dif_pos h3] at heq
            split_ifs at heq <;> (exfalso; have hveq := Fin.ext_iff.1 heq; dsimp only at hveq; omega)
          · have := i₁.isLt
            have := i₂.isLt
            exact Fin.ext (by omega)
        let σ := permOfInj g hg
        have hσ_val : ∀ x : Fin m, (σ ⟨x.val, by omega⟩).val =
            if (τ x).val < v then (τ x).val else (τ x).val + 1 := fun x => by
          change (g ⟨x.val, by omega⟩).val = _
          dsimp only [g]
          rw [dif_pos x.isLt]
          split_ifs <;> rfl
        have hσ_lt : ∀ a b : Fin m, (σ ⟨a.val, by omega⟩ < σ ⟨b.val, by omega⟩ ↔ τ a < τ b) := by
          intro a b
          rw [Fin.lt_def, Fin.lt_def, hσ_val a, hσ_val b]
          split_ifs <;> omega
        have hσ231 : σ ∈ av231 (m + 1) := (mem_av231_iff σ).2 fun hc => by
          rcases (contains_231_iff σ).1 hc with ⟨a, b, c, hab, hbc, hca, hba⟩
          have hτ1 := (Finset.mem_filter.1 ht).1
          by_cases hcm : c.val < m
          · have ham : a.val < m := by omega
            have hbm : b.val < m := by omega
            have hca' : τ ⟨c.val, hcm⟩ < τ ⟨a.val, ham⟩ := (hσ_lt ⟨c.val, hcm⟩ ⟨a.val, ham⟩).1 hca
            have hba' : τ ⟨a.val, ham⟩ < τ ⟨b.val, hbm⟩ := (hσ_lt ⟨a.val, ham⟩ ⟨b.val, hbm⟩).1 hba
            exact (mem_av231_iff τ).1 hτ1 ((contains_231_iff τ).2
              ⟨⟨a.val, ham⟩, ⟨b.val, hbm⟩, ⟨c.val, hcm⟩, hab, hbc, hca', hba'⟩)
          · have hc_lt := c.isLt
            have hc_eq : c.val = m := by omega
            have hsc : (σ c).val = v := by
              have hcn : ¬ c.val < m := hcm
              change (g c).val = v
              dsimp only [g]
              rw [dif_neg hcn]
            have ham : a.val < m := by omega
            have hbm : b.val < m := by omega
            have hca_val : v < (σ a).val := by rw [← hsc]; exact hca
            have ha_ge : v ≤ (τ ⟨a.val, ham⟩).val := by
              by_contra hlt
              have hlt' : (τ ⟨a.val, ham⟩).val < v := not_le.1 hlt
              have hsa : (σ a).val = (τ ⟨a.val, ham⟩).val := by
                have h := hσ_val ⟨a.val, ham⟩
                rw [if_pos hlt'] at h
                exact h
              omega
            have hb_lt_m1 : b.val < m - 1 := by
              by_contra hge
              have hb_eq : b.val = m - 1 := by omega
              have hsb : (σ b).val = v + 1 := by
                have hτb : (τ ⟨b.val, hbm⟩).val = v := by
                  have : (⟨b.val, hbm⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hb_eq
                  rw [this]
                have hsb_eq : (σ b).val = (σ ⟨(⟨b.val, hbm⟩ : Fin m).val, by omega⟩).val :=
                  congrArg (fun x => (σ x).val) (Fin.ext rfl)
                have h := hσ_val ⟨b.val, hbm⟩
                rw [if_neg (by omega)] at h
                omega
              have hba_val : (σ a).val < (σ b).val := hba
              omega
            have ha_gt : v < (τ ⟨a.val, ham⟩).val := by
              refine lt_of_le_of_ne ha_ge fun heq => ?_
              have hτeq : τ ⟨a.val, ham⟩ = τ ⟨m - 1, by omega⟩ := Fin.ext heq.symm
              have heqa : a.val = m - 1 := congrArg Fin.val (τ.injective hτeq)
              omega
            have hτba : τ ⟨a.val, ham⟩ < τ ⟨b.val, hbm⟩ := (hσ_lt ⟨a.val, ham⟩ ⟨b.val, hbm⟩).1 hba
            exact (mem_av231_iff τ).1 hτ1 ((contains_231_iff τ).2
              ⟨⟨a.val, ham⟩, ⟨b.val, hbm⟩, ⟨m - 1, by omega⟩,
                Fin.mk_lt_mk.2 (by omega), Fin.mk_lt_mk.2 hb_lt_m1,
                Fin.mk_lt_mk.2 ha_gt, hτba⟩)
        have hσr : lastAscent σ = r := by
          have hτr := (Finset.mem_filter.1 ht).2
          have hno_last : ¬ σ ⟨m - 1, by omega⟩ < σ ⟨m, Nat.lt_succ_self m⟩ := by
            have hs1 : (σ ⟨m - 1, by omega⟩).val = v + 1 := by
              have h := hσ_val ⟨m - 1, by omega⟩
              rw [if_neg (lt_irrefl v)] at h
              exact h
            have hs2 : (σ ⟨m, Nat.lt_succ_self m⟩).val = v := by
              change (g ⟨m, Nat.lt_succ_self m⟩).val = v
              dsimp only [g]
              rw [dif_neg (lt_irrefl m)]
            rw [Fin.lt_def, hs1, hs2]
            omega
          by_cases hr_one : r = 1
          · subst hr_one
            rw [lastAscent_eq_one_iff] at hτr ⊢
            intro i j hj
            by_cases hjm : j.val < m
            · have him : i.val < m := by omega
              have hj' : (⟨j.val, hjm⟩ : Fin m).val = (⟨i.val, him⟩ : Fin m).val + 1 := hj
              exact (hσ_lt ⟨j.val, hjm⟩ ⟨i.val, him⟩).2 (hτr _ _ hj')
            · have hj_lt : j.val < m + 1 := j.isLt
              have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
              have hs1 : σ i = σ ⟨m - 1, by omega⟩ := congrArg σ hi_eq
              have hs2 : σ j = σ ⟨m, Nat.lt_succ_self m⟩ := congrArg σ hj_eq
              rw [hs1, hs2]
              have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨m - 1, by omega⟩ := by
                simp [Fin.ext_iff]; omega
              exact lt_of_le_of_ne (not_lt.1 hno_last) (fun heq => hne (σ.injective heq))
          · have hr2 : 2 ≤ r := by omega
            have hτeq := (lastAscent_eq_iff τ hr2).1 hτr
            rw [lastAscent_eq_iff σ hr2]
            refine ⟨?_, ?_⟩
            · rw [lastAscent_le_iff σ hr1]
              intro i j hj hij
              have hjm : j.val < m := by
                by_contra hge
                have hj_lt : j.val < m + 1 := j.isLt
                have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
                have hs1 : σ i = σ ⟨m - 1, by omega⟩ := congrArg σ hi_eq
                have hs2 : σ j = σ ⟨m, Nat.lt_succ_self m⟩ := congrArg σ hj_eq
                rw [hs1, hs2] at hij
                exact hno_last hij
              have him : i.val < m := by omega
              have hij' : τ ⟨i.val, him⟩ < τ ⟨j.val, hjm⟩ := (hσ_lt ⟨i.val, him⟩ ⟨j.val, hjm⟩).1 hij
              exact (lastAscent_le_iff τ hr1).1 hτeq.1 ⟨i.val, him⟩ ⟨j.val, hjm⟩ hj hij'
            · rcases hτeq.2 with ⟨i, j, hiq, hj, hij⟩
              exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hiq, hj, (hσ_lt i j).2 hij⟩
        ⟨σ, Finset.mem_filter.2 ⟨hσ231, hσr⟩⟩
      left_inv := fun s => by
        rcases s with ⟨σ, hs⟩
        have hpred := hlast_pred σ hs
        set v := (σ ⟨m, Nat.lt_succ_self m⟩).val
        have hv_lt : v < m := by
          have := (σ ⟨m - 1, by omega⟩).isLt
          omega
        let f : Fin m → Fin m := fun j =>
          if h1 : (σ ⟨j.val, by omega⟩).val < v then
            ⟨(σ ⟨j.val, by omega⟩).val, lt_trans h1 hv_lt⟩
          else
            ⟨(σ ⟨j.val, by omega⟩).val - 1, by
              have := (σ ⟨j.val, by omega⟩).isLt; omega⟩
        let vτ := (f ⟨m - 1, by omega⟩).val
        have hvτ_lt : vτ < m := (f ⟨m - 1, by omega⟩).isLt
        let g : Fin (m + 1) → Fin (m + 1) := fun k =>
          if hk : k.val < m then
            if (f ⟨k.val, hk⟩).val < vτ then
              ⟨(f ⟨k.val, hk⟩).val, by have := (f ⟨k.val, hk⟩).isLt; omega⟩
            else
              ⟨(f ⟨k.val, hk⟩).val + 1, by have := (f ⟨k.val, hk⟩).isLt; omega⟩
          else ⟨vτ, by omega⟩
        have hvτ : vτ = v := by
          dsimp only [vτ, f]
          rw [dif_neg (by omega)]
          dsimp only
          omega
        ext i
        change (g i).val = (σ i).val
        dsimp only [g]
        by_cases him : i.val < m
        · rw [dif_pos him, hvτ]
          have hi1 : i.val < m + 1 := Nat.lt_succ_of_lt him
          have hsi : (σ ⟨i.val, hi1⟩).val = (σ i).val := rfl
          have hne : (σ i).val ≠ v := fun h => by
            have heq : i.val = m := congrArg Fin.val (σ.injective (Fin.ext h))
            omega
          by_cases hltv : (σ i).val < v
          · have hfi : (f ⟨i.val, him⟩).val = (σ i).val := by
              dsimp only [f]
              rw [dif_pos (by rw [hsi]; exact hltv)]
            rw [if_pos (by rw [hfi]; exact hltv)]
            exact hfi
          · have hfi : (f ⟨i.val, him⟩).val = (σ i).val - 1 := by
              dsimp only [f]
              rw [dif_neg (by rw [hsi]; exact hltv)]
            rw [if_neg (by rw [hfi]; omega)]
            dsimp only
            rw [hfi]
            omega
        · have hi_val : i.val = m := Nat.eq_of_le_of_lt_succ (not_lt.1 him) i.isLt
          have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi_val
          subst hi_eq
          rw [dif_neg (lt_irrefl m)]
          exact hvτ
      right_inv := fun t => by
        rcases t with ⟨τ, _⟩
        let v := (τ ⟨m - 1, by omega⟩).val
        have hv_lt : v < m := (τ ⟨m - 1, by omega⟩).isLt
        let g : Fin (m + 1) → Fin (m + 1) := fun k =>
          if hk : k.val < m then
            if (τ ⟨k.val, hk⟩).val < v then
              ⟨(τ ⟨k.val, hk⟩).val, by have := (τ ⟨k.val, hk⟩).isLt; omega⟩
            else
              ⟨(τ ⟨k.val, hk⟩).val + 1, by have := (τ ⟨k.val, hk⟩).isLt; omega⟩
          else ⟨v, by omega⟩
        let vf := (g ⟨m, Nat.lt_succ_self m⟩).val
        have hvf : vf = v := by
          dsimp only [vf, g]
          rw [dif_neg (lt_irrefl m)]
        let f : Fin m → Fin m := fun j =>
          if h1 : (g ⟨j.val, by omega⟩).val < vf then
            ⟨(g ⟨j.val, by omega⟩).val, by omega⟩
          else
            ⟨(g ⟨j.val, by omega⟩).val - 1, by
              have := (g ⟨j.val, by omega⟩).isLt; omega⟩
        ext i
        change (f i).val = (τ i).val
        have hi_lt : i.val < m := i.isLt
        have hτi : (τ ⟨i.val, hi_lt⟩).val = (τ i).val := rfl
        dsimp only [f]
        by_cases hτlt : (τ i).val < v
        · have hgi : (g ⟨i.val, by omega⟩).val = (τ i).val := by
            dsimp only [g]
            rw [dif_pos hi_lt, if_pos (by rw [hτi]; exact hτlt)]
          rw [dif_pos (by rw [hgi, hvf]; exact hτlt)]
          exact hgi
        · have hgi : (g ⟨i.val, by omega⟩).val = (τ i).val + 1 := by
            dsimp only [g]
            rw [dif_pos hi_lt, if_neg (by rw [hτi]; exact hτlt)]
          rw [dif_neg (by rw [hgi, hvf]; omega)]
          dsimp only
          rw [hgi]
          omega }
  have hcard := Fintype.card_congr e
  change S₁.card = S₀.card
  simpa only [Fintype.card_coe] using hcard

private lemma count231_one {m : ℕ} (hm : 1 ≤ m) : count231 m 1 = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero => exact count231_one_one
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 by rfl]
    rw [count231_succ_eq (by omega) le_rfl (by omega)]
    exact ih (by omega)

private lemma count231_eq_sub {m r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    count231 m r = catalan r - catalan (r - 1) := by
  have hrr : count231 m r = count231 r r := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrm
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show r + (d + 1) = (r + d) + 1 by omega]
      rw [count231_succ_eq (by omega) (by omega) (by omega)]
      exact ih (by omega)
  rw [hrr]
  have hpart : (av231 r).card = ∑ j ∈ Finset.Icc 1 r, count231 r j := by
    refine Finset.card_eq_sum_card_fiberwise fun σ _ => ?_
    exact Finset.mem_Icc.2 ⟨lastAscent_ge_one σ, lastAscent_le_n (by omega) σ⟩
  rw [av231_card, show r = (r - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega)] at hpart
  have hprev : ∑ j ∈ Finset.Icc 1 (r - 1), count231 ((r - 1) + 1) j = catalan (r - 1) := by
    have hcongr :
        ∑ j ∈ Finset.Icc 1 (r - 1), count231 ((r - 1) + 1) j =
          ∑ j ∈ Finset.Icc 1 (r - 1), count231 (r - 1) j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      exact count231_succ_eq (by omega) hj.1 hj.2
    rw [hcongr]
    have hpart2 : (av231 (r - 1)).card = ∑ j ∈ Finset.Icc 1 (r - 1), count231 (r - 1) j := by
      refine Finset.card_eq_sum_card_fiberwise fun σ _ => ?_
      exact Finset.mem_Icc.2 ⟨lastAscent_ge_one σ, lastAscent_le_n (by omega) σ⟩
    rw [← hpart2, av231_card]
  rw [hprev, show (r - 1) + 1 = r by omega] at hpart
  omega

/-! ## Section 4: Av(4231, 42513) decomposition and Abel summation -/

private noncomputable def av4231 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π => ¬ Contains π ![4, 2, 3, 1] ∧ ¬ Contains π ![4, 2, 5, 1, 3]

private noncomputable def count' (n k : ℕ) : ℕ :=
  ((av4231 n).filter fun π => lastAscent π = k).card

private lemma count'_eq_count (n k : ℕ) : count' n k = count n k := by
  unfold count' count av4231
  congr 1
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

private lemma count'_of_gt {n k : ℕ} (hn : 1 ≤ n) (hkn : n < k) : count' n k = 0 := by
  rw [count', Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hlast
  have := lastAscent_le_n hn π
  omega

private lemma count'_one {n : ℕ} (_hn : 1 ≤ n) : count' n 1 = 1 := by
  let revP : Equiv.Perm (Fin n) :=
    permOfInj (fun i => ⟨n - 1 - i.val, by omega⟩)
      fun i₁ i₂ h => Fin.ext (by simp [Fin.ext_iff] at h; omega)
  have hrev_dec : ∀ a b : Fin n, a < b → revP b < revP a := fun a b hab => by
    rw [Fin.lt_def]
    show n - 1 - b.val < n - 1 - a.val
    have : a.val < b.val := hab
    omega
  have hset : (av4231 n).filter (fun π => lastAscent π = 1) = {revP} := by
    ext π
    simp only [Finset.mem_filter, av4231, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hlast⟩
      have hdec : ∀ {i₁ i₂ : Fin n}, i₁ < i₂ → π i₂ < π i₁ := fun h12 =>
        decreasing_tail_of_lastAscent_le π (by omega) (Nat.zero_le _) h12
      let f : Fin n → Fin n := fun i => ⟨n - 1 - (π i).val, by omega⟩
      have hf : StrictMono f := fun a b hab => by
        have hba : (π b).val < (π a).val := hdec hab
        simp only [f, Fin.lt_def]
        omega
      have fid := congrFun (fin_strictMono_eq_id f hf)
      ext i
      have hfi := congrArg Fin.val (fid i)
      dsimp only [f, id_eq] at hfi
      have hrev : (revP i).val = n - 1 - i.val := rfl
      omega
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hc
        rcases (contains_4231_iff revP).1 hc with ⟨_, b, c, _, _, hbc, _, _, hbc', _⟩
        exact absurd (lt_trans hbc' (hrev_dec b c hbc)) (lt_irrefl _)
      · intro hc
        rcases (contains_42513_iff revP).1 hc with ⟨_, b, c, _, _, _, hbc, _, _, _, hbe, hea, hac⟩
        have hbc' : revP b < revP c := lt_trans hbe (lt_trans hea hac)
        exact absurd (lt_trans hbc' (hrev_dec b c hbc)) (lt_irrefl _)
      · rw [lastAscent_eq_one_iff]
        intro i j hj
        exact hrev_dec i j (Fin.mk_lt_mk.2 (by omega))
  rw [count', hset, Finset.card_singleton]

private noncomputable def permAt (n : ℕ) (p : Fin (n + 1)) : Finset (Equiv.Perm (Fin (n + 1))) :=
  Finset.univ.filter fun π => π p = ⟨n, Nat.lt_succ_self n⟩

private noncomputable def decodePerm (n : ℕ) (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin (n - p.val))) : Equiv.Perm (Fin (n + 1)) :=
  permOfInj
    (fun i =>
      if h1 : i.val < p.val then ⟨(τ ⟨i.val, by omega⟩).val, by omega⟩
      else if h2 : i.val = p.val then ⟨n, Nat.lt_succ_self n⟩
      else ⟨(τ ⟨n - 1 - (σ ⟨i.val - p.val - 1, by omega⟩).val, by omega⟩).val, by omega⟩)
    (fun i₁ i₂ heq => by
      dsimp only at heq
      split_ifs at heq with h1 h2 h3 h4 h5 h6
      · have : τ ⟨i₁.val, by omega⟩ = τ ⟨i₂.val, by omega⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using heq)
        have := congrArg Fin.val (τ.injective this)
        exact Fin.ext (by simpa using this)
      · exfalso; have hlt := (τ ⟨i₁.val, by omega⟩).isLt; simp [Fin.ext_iff] at heq; omega
      · exfalso
        have hτ : τ ⟨i₁.val, by omega⟩ =
            τ ⟨n - 1 - (σ ⟨i₂.val - p.val - 1, by omega⟩).val, by omega⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using heq)
        have hidx := congrArg Fin.val (τ.injective hτ)
        have hs := (σ ⟨i₂.val - p.val - 1, by omega⟩).isLt
        dsimp only at hidx
        omega
      · exfalso; have hlt := (τ ⟨i₂.val, by omega⟩).isLt; simp [Fin.ext_iff] at heq; omega
      · exact Fin.ext (by omega)
      · exfalso
        have hlt := (τ ⟨n - 1 - (σ ⟨i₂.val - p.val - 1, by omega⟩).val, by omega⟩).isLt
        simp [Fin.ext_iff] at heq
        omega
      · exfalso
        have hτ : τ ⟨n - 1 - (σ ⟨i₁.val - p.val - 1, by omega⟩).val, by omega⟩ =
            τ ⟨i₂.val, by omega⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using heq)
        have hidx := congrArg Fin.val (τ.injective hτ)
        have hs := (σ ⟨i₁.val - p.val - 1, by omega⟩).isLt
        dsimp only at hidx
        omega
      · exfalso
        have hlt := (τ ⟨n - 1 - (σ ⟨i₁.val - p.val - 1, by omega⟩).val, by omega⟩).isLt
        simp [Fin.ext_iff] at heq
        omega
      · have hτ : τ ⟨n - 1 - (σ ⟨i₁.val - p.val - 1, by omega⟩).val, by omega⟩ =
            τ ⟨n - 1 - (σ ⟨i₂.val - p.val - 1, by omega⟩).val, by omega⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using heq)
        have hidx := congrArg Fin.val (τ.injective hτ)
        have hs1 := (σ ⟨i₁.val - p.val - 1, by omega⟩).isLt
        have hs2 := (σ ⟨i₂.val - p.val - 1, by omega⟩).isLt
        have hσeq : σ ⟨i₁.val - p.val - 1, by omega⟩ = σ ⟨i₂.val - p.val - 1, by omega⟩ :=
          Fin.ext (by dsimp only at hidx; omega)
        have hidx2 := congrArg Fin.val (σ.injective hσeq)
        exact Fin.ext (by dsimp only at hidx2; omega))

private def tailIdx (n : ℕ) (p : Fin (n + 1)) (σ : Equiv.Perm (Fin (n - p.val)))
    (i : Fin (n + 1)) (hi : p.val < i.val) : Fin n :=
  ⟨n - 1 - (σ ⟨i.val - p.val - 1, by omega⟩).val, by
    have := (σ ⟨i.val - p.val - 1, by omega⟩).isLt; omega⟩

private lemma tailIdx_ge {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin (n - p.val)))
    (i : Fin (n + 1)) (hi : p.val < i.val) : p.val ≤ (tailIdx n p σ i hi).val := by
  have := (σ ⟨i.val - p.val - 1, by omega⟩).isLt
  simp [tailIdx]
  omega

private lemma tailIdx_symm_val {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin (n - p.val)))
    (i : Fin (n + 1)) (hi : p.val < i.val) :
    (⟨n - 1 - (tailIdx n p σ i hi).val, by have := tailIdx_ge p σ i hi; omega⟩ : Fin (n - p.val)) =
      σ ⟨i.val - p.val - 1, by omega⟩ := by
  refine Fin.ext ?_
  have hlt := (σ ⟨i.val - p.val - 1, by omega⟩).isLt
  simp [tailIdx]
  omega

private lemma decodePerm_apply_lt {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin (n - p.val))) (i : Fin (n + 1)) (hi : i.val < p.val) :
    (decodePerm n p τ σ i).val = (τ ⟨i.val, by omega⟩).val := by
  change (if h1 : i.val < p.val then (⟨(τ ⟨i.val, by omega⟩).val, by omega⟩ : Fin (n + 1))
    else if h2 : i.val = p.val then ⟨n, Nat.lt_succ_self n⟩
    else ⟨(τ ⟨n - 1 - (σ ⟨i.val - p.val - 1, by omega⟩).val, by omega⟩).val, by omega⟩).val =
      (τ ⟨i.val, by omega⟩).val
  rw [dif_pos hi]

private lemma decodePerm_apply_eq {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin (n - p.val))) : decodePerm n p τ σ p = ⟨n, Nat.lt_succ_self n⟩ := by
  change (if h1 : p.val < p.val then (⟨(τ ⟨p.val, by omega⟩).val, by omega⟩ : Fin (n + 1))
    else if h2 : p.val = p.val then ⟨n, Nat.lt_succ_self n⟩
    else ⟨(τ ⟨n - 1 - (σ ⟨p.val - p.val - 1, by omega⟩).val, by omega⟩).val, by omega⟩) =
      ⟨n, Nat.lt_succ_self n⟩
  rw [dif_neg (lt_irrefl p.val), dif_pos rfl]

private lemma decodePerm_apply_gt {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin (n - p.val))) (i : Fin (n + 1)) (hi : p.val < i.val) :
    (decodePerm n p τ σ i).val = (τ (tailIdx n p σ i hi)).val := by
  change (if h1 : i.val < p.val then (⟨(τ ⟨i.val, by omega⟩).val, by omega⟩ : Fin (n + 1))
    else if h2 : i.val = p.val then ⟨n, Nat.lt_succ_self n⟩
    else ⟨(τ ⟨n - 1 - (σ ⟨i.val - p.val - 1, by omega⟩).val, by omega⟩).val, by omega⟩).val =
      (τ (tailIdx n p σ i hi)).val
  rw [dif_neg (not_lt_of_gt hi), dif_neg (by omega)]
  rfl

private lemma decodePerm_tail_lt_iff {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (hτ : lastAscent τ ≤ p.val + 1) (σ : Equiv.Perm (Fin (n - p.val)))
    (i₁ i₂ : Fin (n + 1)) (h1 : p.val < i₁.val) (h2 : p.val < i₂.val) :
    (decodePerm n p τ σ i₁ < decodePerm n p τ σ i₂ ↔
      σ ⟨i₁.val - p.val - 1, by omega⟩ < σ ⟨i₂.val - p.val - 1, by omega⟩) ∧
    (decodePerm n p τ σ i₁ < decodePerm n p τ σ i₂ ↔
      tailIdx n p σ i₂ h2 < tailIdx n p σ i₁ h1) := by
  have ht : ∀ a b : Fin n, p.val ≤ a.val → p.val ≤ b.val → (τ a < τ b ↔ b < a) := by
    intro a b ha hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · have := decreasing_tail_of_lastAscent_le τ hτ ha hab
      exact ⟨fun h => absurd (lt_trans h this) (lt_irrefl _), fun h => absurd (lt_trans hab h) (lt_irrefl _)⟩
    · simp
    · exact ⟨fun _ => hba, fun _ => decreasing_tail_of_lastAscent_le τ hτ hb hba⟩
  have hdec1 := decodePerm_apply_gt p τ σ i₁ h1
  have hdec2 := decodePerm_apply_gt p τ σ i₂ h2
  have hlt1 :
      decodePerm n p τ σ i₁ < decodePerm n p τ σ i₂ ↔
        τ (tailIdx n p σ i₁ h1) < τ (tailIdx n p σ i₂ h2) := by
    rw [Fin.lt_def, hdec1, hdec2, ← Fin.lt_def]
  have hlt2 := ht (tailIdx n p σ i₁ h1) (tailIdx n p σ i₂ h2)
    (tailIdx_ge p σ i₁ h1) (tailIdx_ge p σ i₂ h2)
  have hs1 := (σ ⟨i₁.val - p.val - 1, by omega⟩).isLt
  have hs2 := (σ ⟨i₂.val - p.val - 1, by omega⟩).isLt
  have hlt3 :
      tailIdx n p σ i₂ h2 < tailIdx n p σ i₁ h1 ↔
        σ ⟨i₁.val - p.val - 1, by omega⟩ < σ ⟨i₂.val - p.val - 1, by omega⟩ := by
    rw [Fin.lt_def, Fin.lt_def]
    dsimp only [tailIdx]
    omega
  exact ⟨hlt1.trans (hlt2.trans hlt3), hlt1.trans hlt2⟩

private lemma exists_tailIdx_eq {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin (n - p.val)))
    (k : Fin n) (hk : p.val ≤ k.val) :
    ∃ (i : Fin (n + 1)) (hi : p.val < i.val), tailIdx n p σ i hi = k := by
  let r : Fin (n - p.val) := ⟨n - 1 - k.val, by omega⟩
  let j := σ.symm r
  let i : Fin (n + 1) := ⟨p.val + 1 + j.val, by omega⟩
  have hi : p.val < i.val := by dsimp [i]; omega
  refine ⟨i, hi, Fin.ext ?_⟩
  have hsub : (⟨i.val - p.val - 1, by omega⟩ : Fin (n - p.val)) = j :=
    Fin.ext (by dsimp [i]; omega)
  simp [tailIdx, hsub, j, r]
  omega

private def tailValFin {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hp : π p = ⟨n, Nat.lt_succ_self n⟩) (i : Fin (n + 1)) (hi : p.val < i.val) : Fin n :=
  ⟨(π i).val, by
    have hne : i ≠ p := fun h => by rw [h] at hi; exact lt_irrefl _ hi
    have hnp : (π i).val ≠ n := fun h => hne (π.injective (Fin.ext (by rw [hp]; exact h)))
    have hlt := (π i).isLt
    omega⟩

private noncomputable def encodeTailVals {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hp : π p = ⟨n, Nat.lt_succ_self n⟩) : Finset (Fin n) :=
  Finset.image
    (fun j : Fin (n - p.val) => tailValFin p π hp ⟨p.val + 1 + j.val, by omega⟩ (by dsimp; omega))
    Finset.univ

private lemma encodeTailVals_card {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hp : π p = ⟨n, Nat.lt_succ_self n⟩) : (encodeTailVals p π hp).card = n - p.val := by
  unfold encodeTailVals
  rw [Finset.card_image_of_injective, Finset.card_fin]
  intro j₁ j₂ h
  have hval : (π ⟨p.val + 1 + j₁.val, by omega⟩).val =
      (π ⟨p.val + 1 + j₂.val, by omega⟩).val := congrArg (Fin.val : Fin n → ℕ) h
  have heq := congrArg (Fin.val : Fin (n + 1) → ℕ) (π.injective (Fin.ext hval))
  exact Fin.ext (by dsimp only at heq; omega)

private noncomputable def encodeTau {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hp : π p = ⟨n, Nat.lt_succ_self n⟩) : Equiv.Perm (Fin n) :=
  let m := n - p.val
  let tailVals := encodeTailVals p π hp
  let iso : Fin m ≃o tailVals := tailVals.orderIsoOfFin (encodeTailVals_card p π hp)
  let fτ : Fin n → Fin n := fun i =>
    if hi : i.val < p.val then
      ⟨(π ⟨i.val, by omega⟩).val, by
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ p := by simp [Fin.ext_iff]; omega
        have hnp : (π ⟨i.val, by omega⟩).val ≠ n := fun h =>
          hne (π.injective (Fin.ext (by rw [hp]; exact h)))
        have hlt := (π ⟨i.val, by omega⟩).isLt
        omega⟩
    else (iso ⟨n - 1 - i.val, by omega⟩).1
  permOfInj fτ fun i₁ i₂ h => by
    dsimp only [fτ] at h
    split_ifs at h with h1 h2
    · have hval : (π ⟨i₁.val, by omega⟩).val = (π ⟨i₂.val, by omega⟩).val :=
        congrArg (Fin.val : Fin n → ℕ) h
      have heq := congrArg (Fin.val : Fin (n + 1) → ℕ) (π.injective (Fin.ext hval))
      exact Fin.ext (by dsimp only at heq; exact heq)
    · exfalso
      have hmem := (iso ⟨n - 1 - i₂.val, by omega⟩).2
      rw [← h] at hmem
      change _ ∈ encodeTailVals p π hp at hmem
      unfold encodeTailVals at hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨j, _, hj⟩
      have hval : (π ⟨p.val + 1 + j.val, by omega⟩).val = (π ⟨i₁.val, by omega⟩).val :=
        congrArg (Fin.val : Fin n → ℕ) hj
      have heq := congrArg (Fin.val : Fin (n + 1) → ℕ) (π.injective (Fin.ext hval))
      dsimp only at heq
      omega
    · exfalso
      have hmem := (iso ⟨n - 1 - i₁.val, by omega⟩).2
      rw [h] at hmem
      change _ ∈ encodeTailVals p π hp at hmem
      unfold encodeTailVals at hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨j, _, hj⟩
      have hval : (π ⟨p.val + 1 + j.val, by omega⟩).val = (π ⟨i₂.val, by omega⟩).val :=
        congrArg (Fin.val : Fin n → ℕ) hj
      have heq := congrArg (Fin.val : Fin (n + 1) → ℕ) (π.injective (Fin.ext hval))
      dsimp only at heq
      omega
    · have hiso : (⟨n - 1 - i₁.val, by omega⟩ : Fin m) = ⟨n - 1 - i₂.val, by omega⟩ :=
        iso.injective (Subtype.ext h)
      have hval := congrArg Fin.val hiso
      dsimp only at hval
      exact Fin.ext (by omega)

private lemma encodeTau_apply_lt {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hp : π p = ⟨n, Nat.lt_succ_self n⟩) (i : Fin n) (hi : i.val < p.val) :
    (encodeTau p π hp i).val = (π ⟨i.val, by omega⟩).val := by
  change (if hi' : i.val < p.val then
      (⟨(π ⟨i.val, by omega⟩).val, by
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ p := by simp [Fin.ext_iff]; omega
        have hnp : (π ⟨i.val, by omega⟩).val ≠ n := fun h =>
          hne (π.injective (Fin.ext (by rw [hp]; exact h)))
        have hlt := (π ⟨i.val, by omega⟩).isLt
        omega⟩ : Fin n)
    else ((encodeTailVals p π hp).orderIsoOfFin (encodeTailVals_card p π hp)
      ⟨n - 1 - i.val, by omega⟩).1).val = (π ⟨i.val, by omega⟩).val
  rw [dif_pos hi]

private lemma encodeTau_apply_ge {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hp : π p = ⟨n, Nat.lt_succ_self n⟩) (i : Fin n) (hi : p.val ≤ i.val) :
    encodeTau p π hp i =
      ((encodeTailVals p π hp).orderIsoOfFin (encodeTailVals_card p π hp)
        ⟨n - 1 - i.val, by omega⟩).1 := by
  change (if hi' : i.val < p.val then
      (⟨(π ⟨i.val, by omega⟩).val, by
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ p := by simp [Fin.ext_iff]; omega
        have hnp : (π ⟨i.val, by omega⟩).val ≠ n := fun h =>
          hne (π.injective (Fin.ext (by rw [hp]; exact h)))
        have hlt := (π ⟨i.val, by omega⟩).isLt
        omega⟩ : Fin n)
    else ((encodeTailVals p π hp).orderIsoOfFin (encodeTailVals_card p π hp)
      ⟨n - 1 - i.val, by omega⟩).1) = _
  rw [dif_neg (not_lt_of_ge hi)]

private lemma encodeTau_lastAscent_le {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hp : π p = ⟨n, Nat.lt_succ_self n⟩) :
    lastAscent (encodeTau p π hp) ≤ p.val + 1 := by
  refine lastAscent_le_of_decreasing_tail (encodeTau p π hp) fun {i₁ i₂} hp1 h12 => ?_
  have hp2 : p.val ≤ i₂.val := le_trans hp1 (le_of_lt h12)
  rw [encodeTau_apply_ge p π hp i₂ hp2, encodeTau_apply_ge p π hp i₁ hp1]
  have hidx : (⟨n - 1 - i₂.val, by omega⟩ : Fin (n - p.val)) < ⟨n - 1 - i₁.val, by omega⟩ := by
    rw [Fin.lt_def]; dsimp only; omega
  exact Subtype.mk_lt_mk.1
    (((encodeTailVals p π hp).orderIsoOfFin (encodeTailVals_card p π hp)).strictMono hidx)

private noncomputable def encodeSigma {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hp : π p = ⟨n, Nat.lt_succ_self n⟩) : Equiv.Perm (Fin (n - p.val)) :=
  let tailVals := encodeTailVals p π hp
  let iso : Fin (n - p.val) ≃o tailVals := tailVals.orderIsoOfFin (encodeTailVals_card p π hp)
  let fσ : Fin (n - p.val) → Fin (n - p.val) := fun j =>
    iso.symm ⟨tailValFin p π hp ⟨p.val + 1 + j.val, by omega⟩ (by dsimp; omega),
      Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  permOfInj fσ fun j₁ j₂ h => by
    have h1 := congrArg Subtype.val (iso.symm.injective h)
    have hval : (π ⟨p.val + 1 + j₁.val, by omega⟩).val =
        (π ⟨p.val + 1 + j₂.val, by omega⟩).val := congrArg (Fin.val : Fin n → ℕ) h1
    have h2 := congrArg (Fin.val : Fin (n + 1) → ℕ) (π.injective (Fin.ext hval))
    exact Fin.ext (by dsimp only at h2; omega)

private lemma encodeSigma_apply {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin (n + 1)))
    (hp : π p = ⟨n, Nat.lt_succ_self n⟩) (j : Fin (n - p.val)) :
    encodeSigma p π hp j =
      ((encodeTailVals p π hp).orderIsoOfFin (encodeTailVals_card p π hp)).symm
        ⟨tailValFin p π hp ⟨p.val + 1 + j.val, by omega⟩ (by dsimp; omega),
          Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ :=
  rfl

private noncomputable def permAtEquiv (n : ℕ) (p : Fin (n + 1)) :
    ↥(permAt n p) ≃
      {τ : Equiv.Perm (Fin n) // lastAscent τ ≤ p.val + 1} × Equiv.Perm (Fin (n - p.val)) where
  toFun s :=
    let π := s.1
    have hp : π p = ⟨n, Nat.lt_succ_self n⟩ := (Finset.mem_filter.1 s.2).2
    (⟨encodeTau p π hp, encodeTau_lastAscent_le p π hp⟩, encodeSigma p π hp)
  invFun pair :=
    ⟨decodePerm n p pair.1.1 pair.2,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, decodePerm_apply_eq p pair.1.1 pair.2⟩⟩
  left_inv s := by
    rcases s with ⟨π, hs⟩
    have hp : π p = ⟨n, Nat.lt_succ_self n⟩ := (Finset.mem_filter.1 hs).2
    ext i
    by_cases h1 : i.val < p.val
    · rw [decodePerm_apply_lt p _ _ i h1]
      exact encodeTau_apply_lt p π hp ⟨i.val, by omega⟩ h1
    · by_cases h2 : i.val = p.val
      · have hi : i = p := Fin.ext h2
        rw [hi, decodePerm_apply_eq, hp]
      · have hi : p.val < i.val := by omega
        rw [decodePerm_apply_gt p _ _ i hi]
        have hge := tailIdx_ge p (encodeSigma p π hp) i hi
        have htau := congrArg Fin.val (encodeTau_apply_ge p π hp _ hge)
        rw [htau, tailIdx_symm_val p (encodeSigma p π hp) i hi, encodeSigma_apply p π hp,
          OrderIso.apply_symm_apply]
        have hi_rw : (⟨p.val + 1 + (i.val - p.val - 1), by omega⟩ : Fin (n + 1)) = i :=
          Fin.ext (by dsimp; omega)
        simp only [tailValFin, hi_rw]
  right_inv pair := by
    rcases pair with ⟨⟨τ, hτ⟩, σ⟩
    let π := decodePerm n p τ σ
    have hp : π p = ⟨n, Nat.lt_succ_self n⟩ := decodePerm_apply_eq p τ σ
    let m := n - p.val
    let tailVals := encodeTailVals p π hp
    let iso : Fin m ≃o tailVals := tailVals.orderIsoOfFin (encodeTailVals_card p π hp)
    have he_mem : ∀ r : Fin m, τ ⟨n - 1 - r.val, by omega⟩ ∈ tailVals := fun r => by
      have hk : p.val ≤ (⟨n - 1 - r.val, by omega⟩ : Fin n).val := by simp; omega
      obtain ⟨i, hi, hti⟩ := exists_tailIdx_eq p σ ⟨n - 1 - r.val, by omega⟩ hk
      let j : Fin m := ⟨i.val - p.val - 1, by omega⟩
      have hij : (⟨p.val + 1 + j.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp [j]; omega)
      refine Finset.mem_image.2 ⟨j, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only [tailValFin, π]
      rw [hij, decodePerm_apply_gt p τ σ i hi, hti]
    let e : Fin m → tailVals := fun r => ⟨τ ⟨n - 1 - r.val, by omega⟩, he_mem r⟩
    have he_mono : StrictMono e := fun r₁ r₂ hr => by
      have hr' : (⟨n - 1 - r₂.val, by omega⟩ : Fin n) < ⟨n - 1 - r₁.val, by omega⟩ := by
        rw [Fin.lt_def]; dsimp only; omega
      exact Subtype.mk_lt_mk.2
        (decreasing_tail_of_lastAscent_le τ hτ (by simp; omega) hr')
    have hiso_e : ∀ r : Fin m, iso r = e r := by
      have hcomp : StrictMono (iso.symm ∘ e) := iso.symm.strictMono.comp he_mono
      have hid := fin_strictMono_eq_id _ hcomp
      intro r
      have hr := congrFun hid r
      have := congrArg iso hr
      simpa using this.symm
    apply Prod.ext
    · refine Subtype.ext ?_
      ext i
      by_cases h1 : i.val < p.val
      · rw [encodeTau_apply_lt p π hp i h1]
        exact decodePerm_apply_lt p τ σ ⟨i.val, by omega⟩ h1
      · have hi_ge : p.val ≤ i.val := not_lt.1 h1
        have hsub_lt : n - 1 - i.val < m := by omega
        have htau := congrArg Fin.val (encodeTau_apply_ge p π hp i hi_ge)
        rw [htau]
        have hval : (iso ⟨n - 1 - i.val, hsub_lt⟩).1.val =
            (e ⟨n - 1 - i.val, hsub_lt⟩).1.val :=
          congrArg (fun x : tailVals => x.1.val) (hiso_e ⟨n - 1 - i.val, hsub_lt⟩)
        change (iso ⟨n - 1 - i.val, hsub_lt⟩).1.val = (τ i).val
        rw [hval]
        dsimp only [e]
        congr 2
        exact Fin.ext (by dsimp; omega)
    · ext j
      have harg : (⟨tailValFin p π hp ⟨p.val + 1 + j.val, by omega⟩ (by dsimp; omega),
          Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : tailVals) = e (σ j) := by
        refine Subtype.ext (Fin.ext ?_)
        dsimp only [tailValFin, e, π]
        have hltp : p.val < (⟨p.val + 1 + j.val, by omega⟩ : Fin (n + 1)).val := by dsimp; omega
        rw [decodePerm_apply_gt p τ σ ⟨p.val + 1 + j.val, by omega⟩ hltp]
        have hj_sub : (⟨(⟨p.val + 1 + j.val, by omega⟩ : Fin (n + 1)).val - p.val - 1,
            by omega⟩ : Fin (n - p.val)) = j := Fin.ext (by dsimp; omega)
        simp [tailIdx, hj_sub]
      have hid := hiso_e (σ j)
      have hsymm : iso.symm (e (σ j)) = σ j := by
        rw [← hid, OrderIso.symm_apply_apply]
      rw [encodeSigma_apply p π hp j]
      exact congrArg Fin.val (by rw [show iso.symm _ = iso.symm (e (σ j)) from congrArg iso.symm harg, hsymm])

private lemma decodePerm_avoids_iff {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (hτ : lastAscent τ ≤ p.val + 1) (σ : Equiv.Perm (Fin (n - p.val))) :
    decodePerm n p τ σ ∈ av4231 (n + 1) ↔ τ ∈ av4231 n ∧ σ ∈ av231 (n - p.val) := by
  let π := decodePerm n p τ σ
  have hp_val : (π p).val = n := by rw [decodePerm_apply_eq]
  have hlt_n : ∀ i : Fin (n + 1), i ≠ p → (π i).val < n := fun i hne => by
    have h1 := (π i).isLt
    have h2 : (π i).val ≠ n := fun h => hne (π.injective (Fin.ext (by rw [hp_val]; exact h)))
    omega
  simp only [av4231, av231, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h4231, h42513⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hc
      rcases (contains_4231_iff τ).1 hc with ⟨k0, k1, k2, k3, h01, h12, h23, h31, h12', h20⟩
      have hk1p : k1.val < p.val := by
        by_contra hge
        have hbad := decreasing_tail_of_lastAscent_le τ hτ (not_lt.1 hge) h12
        exact absurd (lt_trans h12' hbad) (lt_irrefl _)
      have hk0p : k0.val < p.val := lt_trans h01 hk1p
      by_cases hk3p : k3.val < p.val
      · have hk2p : k2.val < p.val := lt_trans h23 hk3p
        apply h4231
        refine (contains_4231_iff π).2
          ⟨⟨k0.val, by omega⟩, ⟨k1.val, by omega⟩, ⟨k2.val, by omega⟩, ⟨k3.val, by omega⟩,
            h01, h12, h23, ?_, ?_, ?_⟩
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk3p, decodePerm_apply_lt p τ σ _ hk1p]; exact h31
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk1p, decodePerm_apply_lt p τ σ _ hk2p]; exact h12'
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk2p, decodePerm_apply_lt p τ σ _ hk0p]; exact h20
      · obtain ⟨i3, hi3, hti3⟩ := exists_tailIdx_eq p σ k3 (not_lt.1 hk3p)
        by_cases hk2p : k2.val < p.val
        · apply h4231
          refine (contains_4231_iff π).2
            ⟨⟨k0.val, by omega⟩, ⟨k1.val, by omega⟩, ⟨k2.val, by omega⟩, i3,
              h01, h12, Fin.mk_lt_mk.2 (by omega), ?_, ?_, ?_⟩
          · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_gt p τ σ i3 hi3, decodePerm_apply_lt p τ σ _ hk1p, hti3]; exact h31
          · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk1p, decodePerm_apply_lt p τ σ _ hk2p]; exact h12'
          · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk2p, decodePerm_apply_lt p τ σ _ hk0p]; exact h20
        · obtain ⟨i2, hi2, hti2⟩ := exists_tailIdx_eq p σ k2 (not_lt.1 hk2p)
          have hne23 : i2 ≠ i3 := fun h => by
            subst h
            exact ne_of_lt h23 (hti2.symm.trans hti3)
          rcases lt_or_gt_of_ne hne23 with hi23 | hi32
          · apply h4231
            refine (contains_4231_iff π).2
              ⟨⟨k0.val, by omega⟩, ⟨k1.val, by omega⟩, i2, i3,
                h01, Fin.mk_lt_mk.2 (by omega), hi23, ?_, ?_, ?_⟩
            · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_gt p τ σ i3 hi3, decodePerm_apply_lt p τ σ _ hk1p, hti3]; exact h31
            · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk1p, decodePerm_apply_gt p τ σ i2 hi2, hti2]; exact h12'
            · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_gt p τ σ i2 hi2, decodePerm_apply_lt p τ σ _ hk0p, hti2]; exact h20
          · apply h42513
            refine (contains_42513_iff π).2
              ⟨⟨k0.val, by omega⟩, ⟨k1.val, by omega⟩, p, i3, i2,
                h01, Fin.mk_lt_mk.2 (by omega), hi3, hi32, ?_, ?_, ?_, ?_⟩
            · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_gt p τ σ i3 hi3, decodePerm_apply_lt p τ σ _ hk1p, hti3]; exact h31
            · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk1p, decodePerm_apply_gt p τ σ i2 hi2, hti2]; exact h12'
            · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_gt p τ σ i2 hi2, decodePerm_apply_lt p τ σ _ hk0p, hti2]; exact h20
            · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk0p, hp_val]; exact (τ ⟨k0.val, by omega⟩).isLt
    · intro hc
      rcases (contains_42513_iff τ).1 hc with
        ⟨k0, k1, k2, k3, k4, h01, h12, h23, h34, h31, h14, h40, h02⟩
      have hk3p : k3.val < p.val := by
        by_contra hge
        have hbad := decreasing_tail_of_lastAscent_le τ hτ (not_lt.1 hge) h34
        have hlt : τ k3 < τ k4 := lt_trans h31 h14
        exact absurd (lt_trans hlt hbad) (lt_irrefl _)
      have hk0p : k0.val < p.val := lt_trans h01 (lt_trans h12 (lt_trans h23 hk3p))
      have hk1p : k1.val < p.val := lt_trans h12 (lt_trans h23 hk3p)
      have hk2p : k2.val < p.val := lt_trans h23 hk3p
      by_cases hk4p : k4.val < p.val
      · apply h42513
        refine (contains_42513_iff π).2
          ⟨⟨k0.val, by omega⟩, ⟨k1.val, by omega⟩, ⟨k2.val, by omega⟩,
            ⟨k3.val, by omega⟩, ⟨k4.val, by omega⟩, h01, h12, h23, h34, ?_, ?_, ?_, ?_⟩
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk3p, decodePerm_apply_lt p τ σ _ hk1p]; exact h31
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk1p, decodePerm_apply_lt p τ σ _ hk4p]; exact h14
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk4p, decodePerm_apply_lt p τ σ _ hk0p]; exact h40
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk0p, decodePerm_apply_lt p τ σ _ hk2p]; exact h02
      · obtain ⟨i4, hi4, hti4⟩ := exists_tailIdx_eq p σ k4 (not_lt.1 hk4p)
        apply h42513
        refine (contains_42513_iff π).2
          ⟨⟨k0.val, by omega⟩, ⟨k1.val, by omega⟩, ⟨k2.val, by omega⟩,
            ⟨k3.val, by omega⟩, i4, h01, h12, h23, Fin.mk_lt_mk.2 (by omega), ?_, ?_, ?_, ?_⟩
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk3p, decodePerm_apply_lt p τ σ _ hk1p]; exact h31
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk1p, decodePerm_apply_gt p τ σ i4 hi4, hti4]; exact h14
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_gt p τ σ i4 hi4, decodePerm_apply_lt p τ σ _ hk0p, hti4]; exact h40
        · rw [Fin.lt_def]; dsimp only [π]; rw [decodePerm_apply_lt p τ σ _ hk0p, decodePerm_apply_lt p τ σ _ hk2p]; exact h02
    · intro hc
      rcases (contains_231_iff σ).1 hc with ⟨j0, j1, j2, h01, h12, h20, h01'⟩
      let i0 : Fin (n + 1) := ⟨p.val + 1 + j0.val, by omega⟩
      let i1 : Fin (n + 1) := ⟨p.val + 1 + j1.val, by omega⟩
      let i2 : Fin (n + 1) := ⟨p.val + 1 + j2.val, by omega⟩
      have hi0 : p.val < i0.val := by dsimp [i0]; omega
      have hi1 : p.val < i1.val := by dsimp [i1]; omega
      have hi2 : p.val < i2.val := by dsimp [i2]; omega
      have hs01 : σ ⟨i0.val - p.val - 1, by omega⟩ < σ ⟨i1.val - p.val - 1, by omega⟩ := by
        have hj0 : (⟨i0.val - p.val - 1, by omega⟩ : Fin (n - p.val)) = j0 :=
          Fin.ext (by dsimp [i0]; omega)
        have hj1 : (⟨i1.val - p.val - 1, by omega⟩ : Fin (n - p.val)) = j1 :=
          Fin.ext (by dsimp [i1]; omega)
        rw [hj0, hj1]
        exact h01'
      have hs20 : σ ⟨i2.val - p.val - 1, by omega⟩ < σ ⟨i0.val - p.val - 1, by omega⟩ := by
        have hj2 : (⟨i2.val - p.val - 1, by omega⟩ : Fin (n - p.val)) = j2 :=
          Fin.ext (by dsimp [i2]; omega)
        have hj0 : (⟨i0.val - p.val - 1, by omega⟩ : Fin (n - p.val)) = j0 :=
          Fin.ext (by dsimp [i0]; omega)
        rw [hj2, hj0]
        exact h20
      have hπ01 := ((decodePerm_tail_lt_iff p τ hτ σ i0 i1 hi0 hi1).1).2 hs01
      have hπ20 := ((decodePerm_tail_lt_iff p τ hτ σ i2 i0 hi2 hi0).1).2 hs20
      have hπ1p : π i1 < π p := by
        have := hlt_n i1 (by simp [Fin.ext_iff, i1]; omega)
        rw [Fin.lt_def, hp_val]
        exact this
      exact h4231 ((contains_4231_iff π).2 ⟨p, i0, i1, i2, hi0,
        Fin.mk_lt_mk.2 (by show p.val + 1 + j0.val < p.val + 1 + j1.val; have : j0.val < j1.val := h01; omega),
        Fin.mk_lt_mk.2 (by show p.val + 1 + j1.val < p.val + 1 + j2.val; have : j1.val < j2.val := h12; omega),
        hπ20, hπ01, hπ1p⟩)
  · rintro ⟨⟨hτ4231, hτ42513⟩, hσ231⟩
    refine ⟨?_, ?_⟩
    · intro hc
      rcases (contains_4231_iff π).1 hc with ⟨i0, i1, i2, i3, h01, h12, h23, h31, h12', h20⟩
      have hi1_ne : i1 ≠ p := fun h => by
        have := hlt_n i2 (ne_of_gt (h ▸ h12))
        have hval : (π p).val < (π i2).val := h ▸ h12'
        omega
      have hi2_ne : i2 ≠ p := fun h => by
        have := hlt_n i0 (ne_of_lt (lt_trans h01 (h ▸ h12)))
        have hval : (π p).val < (π i0).val := h ▸ h20
        omega
      have hi3_ne : i3 ≠ p := fun h => by
        have := hlt_n i1 (ne_of_lt (lt_trans h12 (h ▸ h23)))
        have hval : (π p).val < (π i1).val := h ▸ h31
        omega
      by_cases hpi1 : p.val < i1.val
      · have hpi2 : p.val < i2.val := lt_trans hpi1 h12
        have hpi3 : p.val < i3.val := lt_trans hpi2 h23
        have hs12 := ((decodePerm_tail_lt_iff p τ hτ σ i1 i2 hpi1 hpi2).1).1 h12'
        have hs31 := ((decodePerm_tail_lt_iff p τ hτ σ i3 i1 hpi3 hpi1).1).1 h31
        exact hσ231 ((contains_231_iff σ).2 ⟨⟨i1.val - p.val - 1, by omega⟩,
          ⟨i2.val - p.val - 1, by omega⟩, ⟨i3.val - p.val - 1, by omega⟩,
          Fin.mk_lt_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega), hs31, hs12⟩)
      · have hi1p : i1.val < p.val := by
          have : i1.val ≠ p.val := fun h => hi1_ne (Fin.ext h)
          omega
        have hi0p : i0.val < p.val := lt_trans h01 hi1p
        by_cases hi2p : i2.val < p.val
        · by_cases hi3p : i3.val < p.val
          · apply hτ4231
            refine (contains_4231_iff τ).2 ⟨⟨i0.val, by omega⟩, ⟨i1.val, by omega⟩,
              ⟨i2.val, by omega⟩, ⟨i3.val, by omega⟩, h01, h12, h23, ?_, ?_, ?_⟩
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i3 hi3p, ← decodePerm_apply_lt p τ σ i1 hi1p]; exact h31
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i1 hi1p, ← decodePerm_apply_lt p τ σ i2 hi2p]; exact h12'
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i2 hi2p, ← decodePerm_apply_lt p τ σ i0 hi0p]; exact h20
          · have hpi3 : p.val < i3.val := by
              have : i3.val ≠ p.val := fun h => hi3_ne (Fin.ext h)
              omega
            apply hτ4231
            refine (contains_4231_iff τ).2 ⟨⟨i0.val, by omega⟩, ⟨i1.val, by omega⟩,
              ⟨i2.val, by omega⟩, tailIdx n p σ i3 hpi3, h01, h12,
              Fin.mk_lt_mk.2 (by have := tailIdx_ge p σ i3 hpi3; omega), ?_, ?_, ?_⟩
            · rw [Fin.lt_def, ← decodePerm_apply_gt p τ σ i3 hpi3, ← decodePerm_apply_lt p τ σ i1 hi1p]; exact h31
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i1 hi1p, ← decodePerm_apply_lt p τ σ i2 hi2p]; exact h12'
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i2 hi2p, ← decodePerm_apply_lt p τ σ i0 hi0p]; exact h20
        · have hpi2 : p.val < i2.val := by
            have : i2.val ≠ p.val := fun h => hi2_ne (Fin.ext h)
            omega
          have hpi3 : p.val < i3.val := lt_trans hpi2 h23
          have ht23 := ((decodePerm_tail_lt_iff p τ hτ σ i3 i2 hpi3 hpi2).2).1
            (lt_trans h31 h12')
          apply hτ4231
          refine (contains_4231_iff τ).2 ⟨⟨i0.val, by omega⟩, ⟨i1.val, by omega⟩,
            tailIdx n p σ i2 hpi2, tailIdx n p σ i3 hpi3, h01,
            Fin.mk_lt_mk.2 (by have := tailIdx_ge p σ i2 hpi2; omega), ht23, ?_, ?_, ?_⟩
          · rw [Fin.lt_def, ← decodePerm_apply_gt p τ σ i3 hpi3, ← decodePerm_apply_lt p τ σ i1 hi1p]; exact h31
          · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i1 hi1p, ← decodePerm_apply_gt p τ σ i2 hpi2]; exact h12'
          · rw [Fin.lt_def, ← decodePerm_apply_gt p τ σ i2 hpi2, ← decodePerm_apply_lt p τ σ i0 hi0p]; exact h20
    · intro hc
      rcases (contains_42513_iff π).1 hc with
        ⟨i0, i1, i2, i3, i4, h01, h12, h23, h34, h31, h14, h40, h02⟩
      have hi0_ne : i0 ≠ p := fun h => by
        have := hlt_n i2 (ne_of_gt (lt_trans (h ▸ h01) h12)); have : (π p).val < (π i2).val := h ▸ h02; omega
      have hi1_ne : i1 ≠ p := fun h => by
        have := hlt_n i4 (ne_of_gt (lt_trans (h ▸ h12) (lt_trans h23 h34))); have : (π p).val < (π i4).val := h ▸ h14; omega
      have hi3_ne : i3 ≠ p := fun h => by
        have := hlt_n i1 (ne_of_lt (lt_trans h12 (h ▸ h23))); have : (π p).val < (π i1).val := h ▸ h31; omega
      have hi4_ne : i4 ≠ p := fun h => by
        have := hlt_n i0 (ne_of_lt (lt_trans h01 (lt_trans h12 (lt_trans h23 (h ▸ h34))))); have : (π p).val < (π i0).val := h ▸ h40; omega
      by_cases hpi1 : p.val < i1.val
      · have hpi2 : p.val < i2.val := lt_trans hpi1 h12
        have hpi3 : p.val < i3.val := lt_trans hpi2 h23
        have hs12 := ((decodePerm_tail_lt_iff p τ hτ σ i1 i2 hpi1 hpi2).1).1 (lt_trans h14 (lt_trans h40 h02))
        have hs31 := ((decodePerm_tail_lt_iff p τ hτ σ i3 i1 hpi3 hpi1).1).1 h31
        exact hσ231 ((contains_231_iff σ).2 ⟨⟨i1.val - p.val - 1, by omega⟩,
          ⟨i2.val - p.val - 1, by omega⟩, ⟨i3.val - p.val - 1, by omega⟩,
          Fin.mk_lt_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega), hs31, hs12⟩)
      · have hi1p : i1.val < p.val := by
          have : i1.val ≠ p.val := fun h => hi1_ne (Fin.ext h)
          omega
        have hi0p : i0.val < p.val := lt_trans h01 hi1p
        by_cases hi3p : i3.val < p.val
        · have hi2p : i2.val < p.val := lt_trans h23 hi3p
          by_cases hi4p : i4.val < p.val
          · apply hτ42513
            refine (contains_42513_iff τ).2 ⟨⟨i0.val, by omega⟩, ⟨i1.val, by omega⟩,
              ⟨i2.val, by omega⟩, ⟨i3.val, by omega⟩, ⟨i4.val, by omega⟩,
              h01, h12, h23, h34, ?_, ?_, ?_, ?_⟩
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i3 hi3p, ← decodePerm_apply_lt p τ σ i1 hi1p]; exact h31
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i1 hi1p, ← decodePerm_apply_lt p τ σ i4 hi4p]; exact h14
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i4 hi4p, ← decodePerm_apply_lt p τ σ i0 hi0p]; exact h40
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i0 hi0p, ← decodePerm_apply_lt p τ σ i2 hi2p]; exact h02
          · have hpi4 : p.val < i4.val := by
              have : i4.val ≠ p.val := fun h => hi4_ne (Fin.ext h)
              omega
            apply hτ42513
            refine (contains_42513_iff τ).2 ⟨⟨i0.val, by omega⟩, ⟨i1.val, by omega⟩,
              ⟨i2.val, by omega⟩, ⟨i3.val, by omega⟩, tailIdx n p σ i4 hpi4,
              h01, h12, h23, Fin.mk_lt_mk.2 (by have := tailIdx_ge p σ i4 hpi4; omega),
              ?_, ?_, ?_, ?_⟩
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i3 hi3p, ← decodePerm_apply_lt p τ σ i1 hi1p]; exact h31
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i1 hi1p, ← decodePerm_apply_gt p τ σ i4 hpi4]; exact h14
            · rw [Fin.lt_def, ← decodePerm_apply_gt p τ σ i4 hpi4, ← decodePerm_apply_lt p τ σ i0 hi0p]; exact h40
            · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i0 hi0p, ← decodePerm_apply_lt p τ σ i2 hi2p]; exact h02
        · have hpi3 : p.val < i3.val := by
            have : i3.val ≠ p.val := fun h => hi3_ne (Fin.ext h)
            omega
          have hpi4 : p.val < i4.val := lt_trans hpi3 h34
          have ht43 := ((decodePerm_tail_lt_iff p τ hτ σ i3 i4 hpi3 hpi4).2).1
            (lt_trans h31 h14)
          apply hτ4231
          refine (contains_4231_iff τ).2 ⟨⟨i0.val, by omega⟩, ⟨i1.val, by omega⟩,
            tailIdx n p σ i4 hpi4, tailIdx n p σ i3 hpi3, h01,
            Fin.mk_lt_mk.2 (by have := tailIdx_ge p σ i4 hpi4; omega), ht43,
            ?_, ?_, ?_⟩
          · rw [Fin.lt_def, ← decodePerm_apply_gt p τ σ i3 hpi3, ← decodePerm_apply_lt p τ σ i1 hi1p]; exact h31
          · rw [Fin.lt_def, ← decodePerm_apply_lt p τ σ i1 hi1p, ← decodePerm_apply_gt p τ σ i4 hpi4]; exact h14
          · rw [Fin.lt_def, ← decodePerm_apply_gt p τ σ i4 hpi4, ← decodePerm_apply_lt p τ σ i0 hi0p]; exact h40

private lemma decodePerm_lastAscent_eq_top {n : ℕ} (hn : 1 ≤ n) (p : Fin (n + 1)) (hp : p.val = n)
    (τ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin (n - p.val))) :
    lastAscent (decodePerm n p τ σ) = n + 1 := by
  let π := decodePerm n p τ σ
  have hle : lastAscent π ≤ n + 1 := lastAscent_le_n (Nat.succ_pos n) π
  rw [lastAscent_eq_iff π (by omega)]
  refine ⟨hle, ⟨n - 1, by omega⟩, p, by simp; omega, by simp [hp]; omega, ?_⟩
  have h1 : (⟨n - 1, by omega⟩ : Fin (n + 1)).val < p.val := by simp [hp]; omega
  rw [Fin.lt_def]; dsimp only [π]
  rw [decodePerm_apply_lt p τ σ _ h1, decodePerm_apply_eq p τ σ]
  exact (τ _).isLt

private lemma decodePerm_lastAscent_of_lt_one {n : ℕ} (p : Fin (n + 1)) (hp : p.val < n)
    (τ : Equiv.Perm (Fin n)) (hτ : lastAscent τ ≤ p.val + 1)
    (σ : Equiv.Perm (Fin (n - p.val))) (hσ : lastAscent σ = 1) :
    lastAscent (decodePerm n p τ σ) = p.val + 1 := by
  let π := decodePerm n p τ σ
  have hle : lastAscent π ≤ p.val + 1 := by
    rw [lastAscent_le_iff π (Nat.succ_pos p.val)]
    intro i j hj hij
    by_contra hbad
    have hge : p.val ≤ i.val := by omega
    rcases eq_or_lt_of_le hge with hpeq | hpgt
    · have hip : i = p := Fin.ext hpeq.symm
      rw [hip, decodePerm_apply_eq] at hij
      have hjn : j ≠ p := fun h => by subst h; omega
      have hjlt : (π j).val < n := by
        have h1 := (π j).isLt
        have h2 : (π j).val ≠ n := fun h => hjn (π.injective (Fin.ext (by
          rw [decodePerm_apply_eq]; exact h)))
        omega
      have : n < (π j).val := hij
      omega
    · have hjp : p.val < j.val := by omega
      have hs := ((decodePerm_tail_lt_iff p τ hτ σ i j hpgt hjp).1).1 hij
      have hnot := (lastAscent_eq_one_iff σ).1 hσ
        ⟨i.val - p.val - 1, by omega⟩ ⟨j.val - p.val - 1, by omega⟩ (by simp; omega)
      exact absurd (lt_trans hs hnot) (lt_irrefl _)
  by_cases hp0 : p.val = 0
  · rw [hp0] at hle ⊢
    exact le_antisymm hle (lastAscent_ge_one π)
  · rw [lastAscent_eq_iff π (by omega)]
    refine ⟨hle, ⟨p.val - 1, by omega⟩, p, by dsimp; omega, by dsimp; omega, ?_⟩
    have h1 : (⟨p.val - 1, by omega⟩ : Fin (n + 1)).val < p.val := by dsimp; omega
    rw [Fin.lt_def]; dsimp only [π]
    rw [decodePerm_apply_lt p τ σ _ h1, decodePerm_apply_eq p τ σ]
    exact (τ _).isLt

private lemma decodePerm_lastAscent_of_lt_two {n : ℕ} (p : Fin (n + 1)) (hp : p.val < n)
    (τ : Equiv.Perm (Fin n)) (hτ : lastAscent τ ≤ p.val + 1)
    (σ : Equiv.Perm (Fin (n - p.val))) (hσ : 2 ≤ lastAscent σ) :
    lastAscent (decodePerm n p τ σ) = p.val + 1 + lastAscent σ := by
  let π := decodePerm n p τ σ
  let r := lastAscent σ
  have hσeq := (lastAscent_eq_iff σ hσ).1 rfl
  rw [lastAscent_eq_iff π (by omega)]
  refine ⟨?_, ?_⟩
  · rw [lastAscent_le_iff π (by omega)]
    intro i j hj hij
    by_cases hip : i.val < p.val
    · omega
    · by_cases hieq : i.val = p.val
      · have hpi : i = p := Fin.ext hieq
        rw [hpi, decodePerm_apply_eq] at hij
        have hjn : j ≠ p := fun h => by subst h; omega
        have hjlt : (π j).val < n := by
          have h1 := (π j).isLt
          have h2 : (π j).val ≠ n := fun h => hjn (π.injective (Fin.ext (by
            rw [decodePerm_apply_eq]; exact h)))
          omega
        have : n < (π j).val := hij
        omega
      · have hpi : p.val < i.val := by omega
        have hpj : p.val < j.val := by omega
        have hs := ((decodePerm_tail_lt_iff p τ hτ σ i j hpi hpj).1).1 hij
        have hbd := (lastAscent_le_iff σ (by omega)).1 hσeq.1
          ⟨i.val - p.val - 1, by omega⟩ ⟨j.val - p.val - 1, by omega⟩ (by simp; omega) hs
        dsimp only at hbd
        omega
  · rcases hσeq.2 with ⟨a, b, har, hba, hab⟩
    let i0 : Fin (n + 1) := ⟨p.val + 1 + a.val, by omega⟩
    let j0 : Fin (n + 1) := ⟨p.val + 1 + b.val, by omega⟩
    have hi0 : p.val < i0.val := by dsimp [i0]; omega
    have hj0 : p.val < j0.val := by dsimp [j0]; omega
    have hs : σ ⟨i0.val - p.val - 1, by omega⟩ < σ ⟨j0.val - p.val - 1, by omega⟩ := by
      have ha_eq : (⟨i0.val - p.val - 1, by omega⟩ : Fin (n - p.val)) = a :=
        Fin.ext (by dsimp [i0]; omega)
      have hb_eq : (⟨j0.val - p.val - 1, by omega⟩ : Fin (n - p.val)) = b :=
        Fin.ext (by dsimp [j0]; omega)
      rw [ha_eq, hb_eq]
      exact hab
    exact ⟨i0, j0, by dsimp [i0]; omega, by dsimp [i0, j0]; omega,
      ((decodePerm_tail_lt_iff p τ hτ σ i0 j0 hi0 hj0).1).2 hs⟩

private noncomputable def Fcum (n q : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 q, count' n j

private lemma Fcum_eq_filter_card (n q : ℕ) :
    ((av4231 n).filter fun τ => lastAscent τ ≤ q).card = Fcum n q := by
  by_cases hq : q = 0
  · subst hq
    have hempty : (av4231 n).filter (fun τ => lastAscent τ ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro τ _
      have := lastAscent_ge_one τ
      omega
    rw [hempty, Finset.card_empty]
    simp [Fcum]
  · unfold Fcum
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (av4231 n).filter fun τ => lastAscent τ ≤ q)
      (t := Finset.Icc 1 q)
      (f := lastAscent)
      (fun τ hτ => Finset.mem_Icc.2 ⟨lastAscent_ge_one τ, (Finset.mem_filter.1 hτ).2⟩)
    rw [hpart]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    congr 1
    ext τ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨h1, rfl⟩
    · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hj.2⟩, rfl⟩

private lemma count'_succ_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    count' (n + 1) k = Fcum n k +
      ∑ p₁ ∈ Finset.Ico 1 (k - 1), Fcum n p₁ * (catalan (k - p₁) - catalan (k - 1 - p₁)) := by
  let S := (av4231 (n + 1)).filter fun π => lastAscent π = k
  have hpart : S.card = ∑ p : Fin (n + 1), (S ∩ permAt n p).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun π => π⁻¹ ⟨n, Nat.lt_succ_self n⟩)
      (fun _ _ => Finset.mem_univ _) |>.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    ext π
    simp only [Finset.mem_filter, Finset.mem_inter, permAt, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => (Equiv.symm_apply_eq π).trans eq_comm
  have hfiber : ∀ p : Fin (n + 1), (S ∩ permAt n p).card =
      if p.val = n then (if k = n + 1 then Fcum n (n + 1) else 0)
      else if p.val + 1 = k then Fcum n k
      else if p.val + 1 < k - 1 then Fcum n (p.val + 1) * (catalan (k - (p.val + 1)) - catalan (k - 1 - (p.val + 1)))
      else 0 := by
    intro p
    let Aτ : Finset (Equiv.Perm (Fin n)) := (av4231 n).filter fun τ => lastAscent τ ≤ p.val + 1
    let Bσ : Finset (Equiv.Perm (Fin (n - p.val))) := (av231 (n - p.val)).filter fun σ =>
      if p.val = n then k = n + 1
      else if lastAscent σ = 1 then p.val + 1 = k
      else p.val + 1 + lastAscent σ = k
    let e : ↥(S ∩ permAt n p) ≃ ↥Aτ × ↥Bσ :=
      { toFun := fun x =>
          let y := permAtEquiv n p ⟨x.1, (Finset.mem_inter.1 x.2).2⟩
          have hxS := (Finset.mem_inter.1 x.2).1
          have hdec : decodePerm n p y.1.1 y.2 = x.1 := by
            change ((permAtEquiv n p).symm y).1 = x.1
            have hy : y = permAtEquiv n p ⟨x.1, (Finset.mem_inter.1 x.2).2⟩ := rfl
            rw [hy, Equiv.symm_apply_apply]
          have hmemS : decodePerm n p y.1.1 y.2 ∈ av4231 (n + 1) ∧
              lastAscent (decodePerm n p y.1.1 y.2) = k := by
            rw [hdec]; exact Finset.mem_filter.1 hxS
          have hav := (decodePerm_avoids_iff p y.1.1 y.1.2 y.2).1 hmemS.1
          have hA : y.1.1 ∈ Aτ := Finset.mem_filter.2 ⟨hav.1, y.1.2⟩
          have hB : y.2 ∈ Bσ := by
            refine Finset.mem_filter.2 ⟨hav.2, ?_⟩
            split_ifs with hp_eq hσ1
            · rw [decodePerm_lastAscent_eq_top hn p hp_eq y.1.1 y.2] at hmemS
              exact hmemS.2.symm
            · have hlt : p.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hp_eq
              rw [decodePerm_lastAscent_of_lt_one p hlt y.1.1 y.1.2 y.2 hσ1] at hmemS
              exact hmemS.2
            · have hlt : p.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hp_eq
              have h2 : 2 ≤ lastAscent y.2 :=
                Nat.lt_of_le_of_ne (lastAscent_ge_one y.2) (Ne.symm hσ1)
              rw [decodePerm_lastAscent_of_lt_two p hlt y.1.1 y.1.2 y.2 h2] at hmemS
              exact hmemS.2
          (⟨y.1.1, hA⟩, ⟨y.2, hB⟩)
        invFun := fun pair =>
          let τ := pair.1.1
          let hτ : τ ∈ av4231 n ∧ lastAscent τ ≤ p.val + 1 := Finset.mem_filter.1 pair.1.2
          let σ := pair.2.1
          let hσ := Finset.mem_filter.1 pair.2.2
          let π := decodePerm n p τ σ
          have hπ_av : π ∈ av4231 (n + 1) := (decodePerm_avoids_iff p τ hτ.2 σ).2 ⟨hτ.1, hσ.1⟩
          have hπ_last : lastAscent π = k := by
            have hcond := hσ.2
            split_ifs at hcond with hp_eq hσ1
            · rw [hcond]
              exact decodePerm_lastAscent_eq_top hn p hp_eq τ σ
            · have hlt : p.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hp_eq
              rw [decodePerm_lastAscent_of_lt_one p hlt τ hτ.2 σ hσ1, hcond]
            · have hlt : p.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hp_eq
              have h2 : 2 ≤ lastAscent σ :=
                Nat.lt_of_le_of_ne (lastAscent_ge_one σ) (Ne.symm hσ1)
              rw [decodePerm_lastAscent_of_lt_two p hlt τ hτ.2 σ h2, hcond]
          have hπ_at : π ∈ permAt n p :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, decodePerm_apply_eq p τ σ⟩
          ⟨π, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hπ_av, hπ_last⟩, hπ_at⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          change ((permAtEquiv n p).symm (permAtEquiv n p ⟨x.1, (Finset.mem_inter.1 x.2).2⟩)).1 = x.1
          rw [Equiv.symm_apply_apply]
        right_inv := fun pair => by
          rcases pair with ⟨⟨τ, hτ⟩, ⟨σ, hσ⟩⟩
          have hτ2 : lastAscent τ ≤ p.val + 1 := (Finset.mem_filter.1 hτ).2
          have hr := (permAtEquiv n p).right_inv (⟨τ, hτ2⟩, σ)
          have hr1 := congrArg (fun z => z.1.1) hr
          have hr2 := congrArg (fun z => z.2) hr
          exact Prod.ext (Subtype.ext hr1) (Subtype.ext hr2) }
    have hcard : (S ∩ permAt n p).card = Aτ.card * Bσ.card := by
      have h := Fintype.card_congr e
      simpa only [Fintype.card_coe, Fintype.card_prod] using h
    rw [hcard, Fcum_eq_filter_card]
    split_ifs with hp_eq hk_top hpk hp_lt
    · have hB : Bσ = av231 (n - p.val) := by
        ext σ; simp [Bσ, hp_eq, hk_top]
      rw [hB, av231_card, show n - p.val = 0 by omega, catalan_zero, mul_one, hp_eq]
    · have hB : Bσ = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _; simp only [hp_eq, ↓reduceIte]; exact hk_top
      simp [Bσ, hB]
    · have hlt : p.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hp_eq
      have hB : Bσ = (av231 (n - p.val)).filter fun σ => lastAscent σ = 1 := by
        ext σ
        simp only [Bσ, Finset.mem_filter, if_neg hp_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          split_ifs at h2 with hσ1
          · exact hσ1
          · have := lastAscent_ge_one σ; omega
        · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h2, hpk]⟩
      have hcB : Bσ.card = count231 (n - p.val) 1 := by simp [count231, hB]
      rw [hcB, count231_one (by omega), mul_one, hpk]
    · have hlt : p.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hp_eq
      have hB : Bσ = (av231 (n - p.val)).filter fun σ => lastAscent σ = k - (p.val + 1) := by
        ext σ
        simp only [Bσ, Finset.mem_filter, if_neg hp_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          split_ifs at h2 with hσ1
          · exfalso; omega
          · omega
        · rintro ⟨h1, h2⟩
          have hσ1 : lastAscent σ ≠ 1 := by omega
          exact ⟨h1, by rw [if_neg hσ1, h2]; omega⟩
      have hcB : Bσ.card = count231 (n - p.val) (k - (p.val + 1)) := by simp [count231, hB]
      rw [hcB, count231_eq_sub (by omega) (by omega), show k - (p.val + 1) - 1 = k - 1 - (p.val + 1) by omega]
    · have hB : Bσ = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _; simp only [if_neg hp_eq]
        split_ifs with hσ1
        · exact hpk
        · have := lastAscent_ge_one σ; omega
      simp [Bσ, hB]
  rw [show count' (n + 1) k = S.card from rfl, hpart]
  simp_rw [hfiber]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte]
  have hsum_cast :
      ∑ p : Fin n,
          (if (p.val : ℕ) = n then if k = n + 1 then Fcum n (n + 1) else 0
          else if p.val + 1 = k then Fcum n k
          else if p.val + 1 < k - 1 then
            Fcum n (p.val + 1) * (catalan (k - (p.val + 1)) - catalan (k - 1 - (p.val + 1)))
          else 0) =
        ∑ p : Fin n,
          (if p.val + 1 = k then Fcum n k
          else if p.val + 1 < k - 1 then
            Fcum n (p.val + 1) * (catalan (k - (p.val + 1)) - catalan (k - 1 - (p.val + 1)))
          else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [if_neg (ne_of_lt p.isLt)]
  rw [hsum_cast, Fin.sum_univ_eq_sum_range (fun x =>
    if x + 1 = k then Fcum n k
    else if x + 1 < k - 1 then
      Fcum n (x + 1) * (catalan (k - (x + 1)) - catalan (k - 1 - (x + 1)))
    else 0)]
  have hsplit_eq :
      ∑ x ∈ Finset.range n,
          (if x + 1 = k then Fcum n k else 0) + (if k = n + 1 then Fcum n (n + 1) else 0) =
        Fcum n k := by
    by_cases hkn1 : k = n + 1
    · subst hkn1
      have h0 : ∑ x ∈ Finset.range n, (if x + 1 = n + 1 then Fcum n (n + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_range] at hx
        rw [if_neg (by omega)]
      simp only [h0, ↓reduceIte, zero_add]
    · have hklen : k ≤ n := by omega
      rw [if_neg hkn1, add_zero]
      rw [Finset.sum_eq_single (k - 1)]
      · rw [if_pos (by omega)]
      · intro x _ hne
        rw [if_neg (by omega)]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_range.2 (by omega))
  have hsplit_main :
      ∑ x ∈ Finset.range n,
          (if x + 1 = k then Fcum n k
          else if x + 1 < k - 1 then
            Fcum n (x + 1) * (catalan (k - (x + 1)) - catalan (k - 1 - (x + 1)))
          else 0) =
        ∑ x ∈ Finset.range n, (if x + 1 = k then Fcum n k else 0) +
          ∑ x ∈ Finset.range n,
            (if x + 1 < k - 1 then
              Fcum n (x + 1) * (catalan (k - (x + 1)) - catalan (k - 1 - (x + 1)))
            else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> try omega
  rw [hsplit_main]
  have hico :
      ∑ x ∈ Finset.range n,
          (if x + 1 < k - 1 then
            Fcum n (x + 1) * (catalan (k - (x + 1)) - catalan (k - 1 - (x + 1)))
          else 0) =
        ∑ p₁ ∈ Finset.Ico 1 (k - 1), Fcum n p₁ * (catalan (k - p₁) - catalan (k - 1 - p₁)) := by
    have hsub : Finset.Ico 1 (k - 1) ⊆ Finset.image (· + 1) (Finset.range n) := by
      intro p₁ hp₁
      rw [Finset.mem_Ico] at hp₁
      rw [Finset.mem_image]
      exact ⟨p₁ - 1, Finset.mem_range.2 (by omega), by omega⟩
    rw [← Finset.sum_filter (p := fun x => x + 1 < k - 1)]
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      exact Finset.mem_Ico.2 ⟨by omega, hx.2⟩
    · intro x₁ _ x₂ _ h
      omega
    · intro p₁ hp₁
      rw [Finset.mem_Ico] at hp₁
      exact ⟨p₁ - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
    · intro x _
      rfl
  rw [hico]
  linarith [hsplit_eq]

private lemma abel_sum_step {n k : ℕ} (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n + 1) :
    (count' (n + 1) k : ℤ) =
      ∑ p ∈ Finset.range k, (count' n (p + 1) : ℤ) * (catalan (k - 1 - p) : ℤ) := by
  have hrec := count'_succ_recurrence hn hk2 hkn
  have hrecZ :
      (count' (n + 1) k : ℤ) = (Fcum n k : ℤ) +
        ∑ p₁ ∈ Finset.Ico 1 (k - 1),
          (Fcum n p₁ : ℤ) * ((catalan (k - p₁) : ℤ) - (catalan (k - 1 - p₁) : ℤ)) := by
    have h := congrArg (Nat.cast (R := ℤ)) hrec
    push_cast at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [Finset.mem_Ico] at hp₁
    have hle : catalan (k - 1 - p₁) ≤ catalan (k - p₁) := by
      rw [show k - p₁ = (k - 1 - p₁) + 1 by omega]
      exact catalan_le_succ _
    rw [Int.ofNat_sub hle]
  rw [hrecZ]
  have hzero_term :
      (Fcum n (k - 1) : ℤ) * ((catalan (k - (k - 1)) : ℤ) - (catalan (k - 1 - (k - 1)) : ℤ)) = 0 := by
    rw [show k - (k - 1) = 1 by omega, show k - 1 - (k - 1) = 0 by omega,
      catalan_one, catalan_zero, sub_self, mul_zero]
  have hIco_ext :
      ∑ p₁ ∈ Finset.Ico 1 (k - 1),
          (Fcum n p₁ : ℤ) * ((catalan (k - p₁) : ℤ) - (catalan (k - 1 - p₁) : ℤ)) =
        ∑ p₁ ∈ Finset.Ico 1 k,
          (Fcum n p₁ : ℤ) * ((catalan (k - p₁) : ℤ) - (catalan (k - 1 - p₁) : ℤ)) := by
    rw [show k = (k - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    rw [show (k - 1) + 1 = k by omega]
    linarith [hzero_term]
  rw [hIco_ext]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have h2 :
      ∑ p₁ ∈ Finset.Ico 1 k, (Fcum n p₁ : ℤ) * (catalan (k - 1 - p₁) : ℤ) =
        ∑ q ∈ Finset.Icc 1 k, (Fcum n (q - 1) : ℤ) * (catalan (k - q) : ℤ) := by
    rw [show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) from by
      ext x; simp [Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp)]
    have hF0 : (Fcum n (1 - 1) : ℤ) = 0 := by simp [Fcum]
    rw [hF0, zero_mul, zero_add]
    refine Finset.sum_bij (fun p₁ _ => p₁ + 1) ?_ ?_ ?_ ?_
    · intro p₁ hp₁
      rw [Finset.mem_Ico] at hp₁
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro x₁ _ x₂ _ h; omega
    · intro q hq
      rw [Finset.mem_Icc] at hq
      exact ⟨q - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
    · intro p₁ _
      rw [Nat.add_sub_cancel, show k - 1 - p₁ = k - (p₁ + 1) by omega]
  have h1' :
      (Fcum n k : ℤ) + ∑ p₁ ∈ Finset.Ico 1 k, (Fcum n p₁ : ℤ) * (catalan (k - p₁) : ℤ) =
        ∑ q ∈ Finset.Icc 1 k, (Fcum n q : ℤ) * (catalan (k - q) : ℤ) := by
    have hIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
      ext x; simp [Finset.mem_Icc, Finset.mem_Ico]
    rw [hIcc, Finset.sum_Ico_succ_top (by omega), Nat.sub_self, catalan_zero, Nat.cast_one,
      mul_one, add_comm]
  rw [← add_sub_assoc, h1', h2, ← Finset.sum_sub_distrib]
  have hdiff :
      ∑ q ∈ Finset.Icc 1 k,
          ((Fcum n q : ℤ) * (catalan (k - q) : ℤ) - (Fcum n (q - 1) : ℤ) * (catalan (k - q) : ℤ)) =
        ∑ q ∈ Finset.Icc 1 k, (count' n q : ℤ) * (catalan (k - q) : ℤ) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_Icc] at hq
    have hF : Fcum n q = Fcum n (q - 1) + count' n q := by
      unfold Fcum
      rw [show q = (q - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    have hFZ : (Fcum n q : ℤ) - (Fcum n (q - 1) : ℤ) = (count' n q : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) hF
      push_cast at this
      linarith
    calc
      (Fcum n q : ℤ) * (catalan (k - q) : ℤ) - (Fcum n (q - 1) : ℤ) * (catalan (k - q) : ℤ)
          = ((Fcum n q : ℤ) - (Fcum n (q - 1) : ℤ)) * (catalan (k - q) : ℤ) := by ring
      _ = (count' n q : ℤ) * (catalan (k - q) : ℤ) := by rw [hFZ]
  rw [hdiff]
  refine Finset.sum_bij (fun q _ => q - 1) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_Icc] at hq
    exact Finset.mem_range.2 (by omega)
  · intro q₁ h1 q₂ h2 h
    rw [Finset.mem_Icc] at h1 h2
    omega
  · intro p hp
    rw [Finset.mem_range] at hp
    exact ⟨p + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Nat.add_sub_cancel p 1⟩
  · intro q hq
    rw [Finset.mem_Icc] at hq
    rw [show q - 1 + 1 = q by omega, show k - 1 - (q - 1) = k - q by omega]

private lemma count'_eq_Ttilde :
    ∀ n k : ℕ, 1 ≤ k → k ≤ n → (count' n k : ℤ) = Ttilde (n - 1) (k - 1) := by
  intro n
  induction n with
  | zero =>
    intro k hk1 hkn
    omega
  | succ n ih =>
    intro k hk1 hkn
    cases n with
    | zero =>
      have hk : k = 1 := by omega
      subst hk
      simp [count'_one le_rfl, Ttilde]
    | succ m =>
      let n' := m + 1
      change (count' (n' + 1) k : ℤ) = Ttilde n' (k - 1)
      by_cases hk_one : k = 1
      · subst hk_one
        simp [count'_one (by omega : 1 ≤ n' + 1), Ttilde]
      · have hk2 : 2 ≤ k := by omega
        rw [abel_sum_step (by omega : 1 ≤ n') hk2 hkn]
        have hcongr :
            ∑ p ∈ Finset.range k, (count' n' (p + 1) : ℤ) * (catalan (k - 1 - p) : ℤ) =
              ∑ p ∈ Finset.range k, Ttilde (n' - 1) p * (catalan (k - 1 - p) : ℤ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_range] at hp
          by_cases hpn : p + 1 ≤ n'
          · rw [ih (p + 1) (by omega) hpn]
            dsimp only [n']
            simp only [Nat.add_sub_cancel]
          · have hpeq : p = n' := by omega
            subst hpeq
            rw [count'_of_gt (by omega : 1 ≤ n') (by omega : n' < n' + 1)]
            have hz := Ttilde_edge_zero (n' - 1)
            rw [show (n' - 1) + 1 = n' by omega] at hz
            rw [hz]
            simp
        rw [hcongr, show k = (k - 1) + 1 by omega]
        exact Ttilde_conv n' (k - 1) (by omega)

theorem main_proof : ∀ n k : ℕ, 1 ≤ k → k ≤ n → (count n k : ℚ) = T (n - 1) (k - 1) := by
  intro n k hk1 hkn
  rw [← count'_eq_count, T_eq_Ttilde]
  have h := count'_eq_Ttilde n k hk1 hkn
  exact_mod_cast h

end OMA.A069269Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a069269.main := by
  exact OMA.A069269Proof.main_proof
