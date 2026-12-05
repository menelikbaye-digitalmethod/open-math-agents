import OMAReductions.R_Erdos30_erdos_30_R1_H2_R1

/-!
# Distribution bound for perfect difference sets (step H2 of Erdos30.erdos_30.R1.H2.R1)

We prove that for every sufficiently large perfect difference set `D ⊆ ZMod m` (with `k = D.card`
and `m = k^2 - k + 1`) and every `x : ZMod m`,
`16 * ∑ d ∈ D, p d + 8 * ∑ d ∈ D, g d ≤ 3 * m * D.card`.

Let `h d = 16 * p d + 8 * g d` and let `ht u = m * h u - ∑ v, h v` be its mean-zero centering.
Because `D` is a perfect difference set, the shift variance satisfies the exact identity
`∑ s : ZMod m, (∑ d ∈ D, ht (d + s))^2 = (k - 1) * ∑ u : ZMod m, (ht u)^2`.
Averaging `∑ d ∈ D, ht (d + s)` over a short window `0 ≤ s < L = 3000 * k`:
- Cauchy-Schwarz and the variance identity bound the window average from above by `m^2 * k / 2`.
- `g` is globally 4-Lipschitz on the circle `ZMod m`, while `p` is 2-Lipschitz outside two
  jump intervals of length `L`, each containing at most `O(sqrt L)` elements of the Sidon set `D`.
- Combining with the exact mean `∑ u, h u ≤ 2 * m^2 + 16 * m + 8` yields the bound for `k ≥ 10^11`.
-/

namespace OMA.Erdos30R1H2R1H2

open Finset

private def pFun {m : ℕ} (x d : ZMod m) : ℤ :=
  if d.val < x.val then (x.val : ℤ) - 2 * d.val else 2 * (d.val : ℤ) - x.val - m

private def gFun {m : ℕ} (d : ZMod m) : ℤ :=
  max 0 ((m : ℤ) - 4 * min (d.val : ℤ) ((m : ℤ) - d.val))

private def hFun {m : ℕ} (x d : ZMod m) : ℤ :=
  16 * pFun x d + 8 * gFun d

private lemma diff_inj_of_sidon {m : ℕ} {D : Finset (ZMod m)}
    (hSidon : IsSidon (D : Set (ZMod m)))
    {b₁ c₁ b₂ c₂ : ZMod m} (hb₁ : b₁ ∈ D) (hc₁ : c₁ ∈ D) (hb₂ : b₂ ∈ D) (hc₂ : c₂ ∈ D)
    (hne : b₁ ≠ c₁) (heq : b₁ - c₁ = b₂ - c₂) : b₁ = b₂ ∧ c₁ = c₂ := by
  have hsum : b₁ + c₂ = b₂ + c₁ := by
    have := congrArg (· + (c₁ + c₂)) heq
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  rcases hSidon b₁ hb₁ b₂ hb₂ c₂ hc₂ c₁ hc₁ hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨h1, h2.symm⟩
  · exact absurd h1 hne

private lemma offDiag_bij_erase_zero {m : ℕ} [NeZero m] {D : Finset (ZMod m)}
    (hSidon : IsSidon (D : Set (ZMod m)))
    (hFull : ∀ z : ZMod m, z ≠ 0 → ∃ b ∈ D, ∃ c ∈ D, b - c = z)
    (F : ZMod m → ℤ) :
    ∑ b ∈ D, ∑ c ∈ D, F (b - c) =
      ((D.card : ℤ) - 1) * F 0 + ∑ z : ZMod m, F z := by
  classical
  have hbij : ∑ p ∈ D.offDiag, F (p.1 - p.2) = ∑ z ∈ (univ : Finset (ZMod m)).erase 0, F z := by
    refine Finset.sum_bij (fun p _ => p.1 - p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_offDiag] at hp
      rw [mem_erase]
      exact ⟨sub_ne_zero.mpr hp.2.2, mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_offDiag] at hp₁ hp₂
      obtain ⟨h1, h2⟩ := diff_inj_of_sidon hSidon hp₁.1 hp₁.2.1 hp₂.1 hp₂.2.1 hp₁.2.2 heq
      exact Prod.ext h1 h2
    · intro z hz
      rw [mem_erase] at hz
      obtain ⟨b, hb, c, hc, hbc⟩ := hFull z hz.1
      refine ⟨(b, c), mem_offDiag.mpr ⟨hb, hc, ?_⟩, hbc⟩
      intro h
      exact hz.1 (hbc ▸ sub_eq_zero.mpr h)
    · intro _ _
      rfl
  have hsplit : ∑ b ∈ D, ∑ c ∈ D, F (b - c) =
      (∑ p ∈ D.offDiag, F (p.1 - p.2)) + ∑ d ∈ D, F (d - d) := by
    rw [← Finset.sum_product']
    have hdisj : Disjoint D.offDiag D.diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_offDiag] at hp1
      rw [mem_diag] at hp2
      exact hp1.2.2 hp2.2
    have hunion : D.offDiag ∪ D.diag = D ×ˢ D := by
      ext p
      simp only [mem_union, mem_offDiag, mem_diag, mem_product]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, h2 ▸ h1⟩
      · rintro ⟨h1, h2⟩
        by_cases h : p.1 = p.2
        · exact Or.inr ⟨h1, h⟩
        · exact Or.inl ⟨h1, h2, h⟩
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    rw [Finset.sum_diag]
  rw [hsplit, hbij]
  have hzero : ∑ d ∈ D, F (d - d) = (D.card : ℤ) * F 0 := by
    simp [sub_self]
  have herase : (∑ z ∈ (univ : Finset (ZMod m)).erase 0, F z) + F 0 = ∑ z : ZMod m, F z :=
    Finset.sum_erase_add univ F (mem_univ 0)
  linarith

private lemma card_mul_sub_one_eq {m : ℕ} [NeZero m] {D : Finset (ZMod m)}
    (hSidon : IsSidon (D : Set (ZMod m)))
    (hFull : ∀ z : ZMod m, z ≠ 0 → ∃ b ∈ D, ∃ c ∈ D, b - c = z) :
    (m : ℤ) = (D.card : ℤ) ^ 2 - (D.card : ℤ) + 1 := by
  have h := offDiag_bij_erase_zero hSidon hFull (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
  linarith

private lemma variance_identity {m : ℕ} [NeZero m] {D : Finset (ZMod m)}
    (hSidon : IsSidon (D : Set (ZMod m)))
    (hFull : ∀ z : ZMod m, z ≠ 0 → ∃ b ∈ D, ∃ c ∈ D, b - c = z)
    (f : ZMod m → ℤ) (hsum : ∑ u : ZMod m, f u = 0) :
    ∑ s : ZMod m, (∑ d ∈ D, f (d + s)) ^ 2 =
      ((D.card : ℤ) - 1) * ∑ u : ZMod m, (f u) ^ 2 := by
  let F : ZMod m → ℤ := fun z => ∑ u : ZMod m, f (z + u) * f u
  have h1 : ∑ s : ZMod m, (∑ d ∈ D, f (d + s)) ^ 2 = ∑ b ∈ D, ∑ c ∈ D, F (b - c) := by
    calc
      ∑ s : ZMod m, (∑ d ∈ D, f (d + s)) ^ 2
          = ∑ s : ZMod m, ∑ b ∈ D, ∑ c ∈ D, f (b + s) * f (c + s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [sq, Finset.sum_mul_sum]
      _ = ∑ b ∈ D, ∑ s : ZMod m, ∑ c ∈ D, f (b + s) * f (c + s) := Finset.sum_comm
      _ = ∑ b ∈ D, ∑ c ∈ D, ∑ s : ZMod m, f (b + s) * f (c + s) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ b ∈ D, ∑ c ∈ D, F (b - c) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
            dsimp only [F]
            refine Fintype.sum_equiv (Equiv.addLeft c) _ _ fun s => ?_
            change f (b + s) * f (c + s) = f (b - c + (c + s)) * f (c + s)
            congr 2
            ring
  rw [h1, offDiag_bij_erase_zero hSidon hFull F]
  have hF0 : F 0 = ∑ u : ZMod m, (f u) ^ 2 := by
    simp [F, sq]
  have hFsum : ∑ z : ZMod m, F z = 0 := by
    calc
      ∑ z : ZMod m, ∑ u : ZMod m, f (z + u) * f u
          = ∑ u : ZMod m, ∑ z : ZMod m, f (z + u) * f u := Finset.sum_comm
      _ = ∑ u : ZMod m, (∑ z : ZMod m, f (z + u)) * f u := by
            refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul]
      _ = ∑ u : ZMod m, 0 * f u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hshift : ∑ z : ZMod m, f (z + u) = ∑ z : ZMod m, f z :=
              Fintype.sum_equiv (Equiv.addRight u) _ _ fun _ => rfl
            rw [hshift, hsum]
      _ = 0 := by simp
  rw [hF0, hFsum, add_zero]

private lemma sq_sum_le_card_mul_sum_sq (s : Finset ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma sidon_interval_card {m L a : ℕ} [NeZero m] {D I : Finset (ZMod m)}
    (hSidon : IsSidon (D : Set (ZMod m))) (hID : I ⊆ D) (hLm : L < m)
    (hI : ∀ d ∈ I, a ≤ d.val ∧ d.val < a + L) :
    I.card * (I.card - 1) ≤ 2 * L := by
  classical
  let P := (I ×ˢ I).filter (fun q => q.2.val < q.1.val)
  let Q := (I ×ˢ I).filter (fun q => q.1.val < q.2.val)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [P, Q, mem_filter] at h1 h2
    omega
  have hunion : P ∪ Q = I.offDiag := by
    ext q
    simp only [P, Q, mem_union, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hlt⟩)
      · exact ⟨h1, h2, fun h => by rw [h] at hlt; omega⟩
      · exact ⟨h1, h2, fun h => by rw [h] at hlt; omega⟩
    · rintro ⟨h1, h2, hne⟩
      have hvalne : q.1.val ≠ q.2.val := fun h => hne (ZMod.val_injective m h)
      rcases lt_or_gt_of_ne hvalne with hlt | hlt
      · exact Or.inr ⟨⟨h1, h2⟩, hlt⟩
      · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [P, Q, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [P, Q, mem_filter, mem_product] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have hcardOff : I.offDiag.card = I.card * (I.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have h2P : 2 * P.card = I.card * (I.card - 1) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcardOff, hPQ] at this
    omega
  have hPle : P.card ≤ L := by
    have himg : P.image (fun q => (q.1 - q.2).val) ⊆ Finset.range L := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
      simp only [P, mem_filter, mem_product] at hq
      have h1 := hI q.1 hq.1.1
      have h2 := hI q.2 hq.1.2
      have hdiff_lt : q.1.val - q.2.val < L := by omega
      have hcast : q.1 - q.2 = ((q.1.val - q.2.val : ℕ) : ZMod m) := by
        symm
        apply eq_sub_of_add_eq
        calc
          ((q.1.val - q.2.val : ℕ) : ZMod m) + q.2
              = ((q.1.val - q.2.val : ℕ) : ZMod m) + (q.2.val : ZMod m) := by
                rw [ZMod.natCast_zmod_val]
          _ = (((q.1.val - q.2.val) + q.2.val : ℕ) : ZMod m) := by rw [← Nat.cast_add]
          _ = (q.1.val : ZMod m) := by rw [Nat.sub_add_cancel hq.2.le]
          _ = q.1 := ZMod.natCast_zmod_val q.1
      rw [hcast, ZMod.val_natCast_of_lt (lt_trans hdiff_lt hLm)]
      exact mem_range.mpr hdiff_lt
    have hinj : Set.InjOn (fun q : ZMod m × ZMod m => (q.1 - q.2).val) (P : Set _) := by
      intro q₁ hq₁ q₂ hq₂ heq
      simp only [mem_coe, P, mem_filter, mem_product] at hq₁ hq₂
      have hsub : q₁.1 - q₁.2 = q₂.1 - q₂.2 := ZMod.val_injective m heq
      have hne : q₁.1 ≠ q₁.2 := fun h => by rw [h] at hq₁; omega
      obtain ⟨e1, e2⟩ := diff_inj_of_sidon hSidon (hID hq₁.1.1) (hID hq₁.1.2)
        (hID hq₂.1.1) (hID hq₂.1.2) hne hsub
      exact Prod.ext e1 e2
    calc
      P.card = (P.image (fun q => (q.1 - q.2).val)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range L).card := Finset.card_le_card himg
      _ = L := Finset.card_range L
  omega

private lemma sum_two_mul_range (n : ℕ) :
    ∑ u ∈ Finset.range n, (2 * (u : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_p_range (m t : ℕ) (ht : t ≤ m) :
    ∑ u ∈ Finset.range m, (if u < t then (t : ℤ) - 2 * u else 2 * (u : ℤ) - t - m) =
      2 * (t : ℤ) - m := by
  have hsplit : ∑ u ∈ Finset.range m,
        (if u < t then (t : ℤ) - 2 * u else 2 * (u : ℤ) - t - m) =
      (∑ u ∈ Finset.range t,
        (if u < t then (t : ℤ) - 2 * u else 2 * (u : ℤ) - t - m)) +
      ∑ v ∈ Finset.range (m - t),
        (if t + v < t then (t : ℤ) - 2 * ↑(t + v) else 2 * ↑(t + v) - t - m) := by
    have hrange : Finset.range m = Finset.range (t + (m - t)) := by rw [Nat.add_sub_of_le ht]
    rw [hrange]
    exact Finset.sum_range_add (fun u => if u < t then (t : ℤ) - 2 * u else 2 * (u : ℤ) - t - m)
      t (m - t)
  rw [hsplit]
  have hleft : ∑ u ∈ Finset.range t,
      (if u < t then (t : ℤ) - 2 * u else 2 * (u : ℤ) - t - m) = (t : ℤ) := by
    have hite : ∀ u ∈ Finset.range t,
        (if u < t then (t : ℤ) - 2 * u else 2 * (u : ℤ) - t - m) = (t : ℤ) - 2 * u :=
      fun u hu => if_pos (mem_range.mp hu)
    rw [Finset.sum_congr rfl hite, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sum_two_mul_range]
    ring
  have hright : ∑ v ∈ Finset.range (m - t),
      (if t + v < t then (t : ℤ) - 2 * ↑(t + v) else 2 * ↑(t + v) - t - m) = (t : ℤ) - m := by
    have hcast : ((m - t : ℕ) : ℤ) = (m : ℤ) - t := Nat.cast_sub ht
    have hite : ∀ v ∈ Finset.range (m - t),
        (if t + v < t then (t : ℤ) - 2 * ↑(t + v) else 2 * ↑(t + v) - t - m) =
          2 * (v : ℤ) - ((m - t : ℕ) : ℤ) := by
      intro v _
      rw [if_neg (by omega)]
      push_cast
      linarith
    rw [Finset.sum_congr rfl hite, Finset.sum_sub_distrib, sum_two_mul_range,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcast]
    ring
  rw [hleft, hright]
  ring

private lemma sum_p_eq (m : ℕ) [NeZero m] (x : ZMod m) :
    ∑ d : ZMod m, pFun x d = 2 * (x.val : ℤ) - m := by
  have h1 : ∑ d : ZMod m, pFun x d =
      ∑ u ∈ Finset.range m, (if u < x.val then (x.val : ℤ) - 2 * u
        else 2 * (u : ℤ) - x.val - m) := by
    refine Finset.sum_bij (fun d _ => d.val) ?_ ?_ ?_ ?_
    · intro d _; exact mem_range.mpr (ZMod.val_lt d)
    · intro d₁ _ d₂ _ h; exact ZMod.val_injective m h
    · intro u hu
      exact ⟨(u : ZMod m), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hu)⟩
    · intro _ _; rfl
  rw [h1]
  exact sum_p_range m x.val (ZMod.val_lt x).le

private lemma sum_g_bounds (m : ℕ) [NeZero m] :
    (m : ℤ) ^ 2 ≤ 4 * ∑ d : ZMod m, gFun d ∧
    4 * ∑ d : ZMod m, gFun d ≤ (m : ℤ) ^ 2 + 4 := by
  have hm : 0 < m := NeZero.pos m
  have h1 : ∑ d : ZMod m, gFun d =
      ∑ u ∈ Finset.range m, max 0 ((m : ℤ) - 4 * min (u : ℤ) ((m : ℤ) - u)) := by
    refine Finset.sum_bij (fun d _ => d.val) ?_ ?_ ?_ ?_
    · intro d _; exact mem_range.mpr (ZMod.val_lt d)
    · intro d₁ _ d₂ _ h; exact ZMod.val_injective m h
    · intro u hu
      exact ⟨(u : ZMod m), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hu)⟩
    · intro _ _; rfl
  rw [h1]
  let q := m / 4
  let r := m % 4
  have hqr : m = 4 * q + r := (Nat.div_add_mod m 4).symm
  have hr : r < 4 := Nat.mod_lt m (by norm_num)
  let S₁ := Finset.Icc 1 q
  let S₂ := Finset.Icc (m - q) (m - 1)
  have hsupp : ∀ u ∈ Finset.range m,
      u ≠ 0 → u ∉ S₁ → u ∉ S₂ → max 0 ((m : ℤ) - 4 * min (u : ℤ) ((m : ℤ) - u)) = 0 := by
    intro u hu h0 hS1 hS2
    rw [mem_range] at hu
    simp only [S₁, S₂, mem_Icc, not_and, not_le] at hS1 hS2
    have hq1 : q + 1 ≤ u := by
      have := hS1 (by omega)
      omega
    have hq2 : q + 1 ≤ m - u := by
      by_cases h : m - q ≤ u
      · have := hS2 h; omega
      · omega
    have hmin : (q + 1 : ℤ) ≤ min (u : ℤ) ((m : ℤ) - u) := by
      apply le_min <;> omega
    exact max_eq_left (by omega)
  have hsub : insert 0 (S₁ ∪ S₂) ⊆ Finset.range m := by
    intro u hu
    simp only [mem_insert, mem_union, S₁, S₂, mem_Icc, mem_range] at hu ⊢
    omega
  have hsum_eq : ∑ u ∈ Finset.range m, max 0 ((m : ℤ) - 4 * min (u : ℤ) ((m : ℤ) - u)) =
      ∑ u ∈ insert 0 (S₁ ∪ S₂), max 0 ((m : ℤ) - 4 * min (u : ℤ) ((m : ℤ) - u)) := by
    symm
    refine Finset.sum_subset hsub fun u hu hnot => ?_
    simp only [mem_insert, mem_union, not_or] at hnot
    exact hsupp u hu hnot.1 hnot.2.1 hnot.2.2
  rw [hsum_eq]
  have h0not : (0 : ℕ) ∉ S₁ ∪ S₂ := by
    simp only [mem_union, S₁, S₂, mem_Icc]
    omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [S₁, S₂, mem_Icc] at h1 h2
    omega
  rw [Finset.sum_insert h0not, Finset.sum_union hdisj]
  have hg0 : max 0 ((m : ℤ) - 4 * min ((0 : ℕ) : ℤ) ((m : ℤ) - (0 : ℕ))) = (m : ℤ) := by
    simp
  have hgS1 : ∑ u ∈ S₁, max 0 ((m : ℤ) - 4 * min (u : ℤ) ((m : ℤ) - u)) =
      ∑ u ∈ S₁, ((m : ℤ) - 4 * u) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [S₁, mem_Icc] at hu
    have hmin : min (u : ℤ) ((m : ℤ) - u) = (u : ℤ) := min_eq_left (by omega)
    rw [hmin]
    exact max_eq_right (by omega)
  have hgS2 : ∑ u ∈ S₂, max 0 ((m : ℤ) - 4 * min (u : ℤ) ((m : ℤ) - u)) =
      ∑ u ∈ S₁, ((m : ℤ) - 4 * u) := by
    rw [← hgS1]
    refine Finset.sum_bij (fun u _ => m - u) ?_ ?_ ?_ ?_
    · intro u hu; simp only [S₁, S₂, mem_Icc] at hu ⊢; omega
    · intro u₁ hu₁ u₂ hu₂ heq; simp only [S₂, mem_Icc] at hu₁ hu₂; omega
    · intro v hv; simp only [S₁, S₂, mem_Icc] at hv ⊢; exact ⟨m - v, by omega, by omega⟩
    · intro u hu
      simp only [S₂, mem_Icc] at hu
      have hcast : ((m - u : ℕ) : ℤ) = (m : ℤ) - u := Nat.cast_sub (by omega)
      rw [hcast]
      congr 2
      rw [min_comm]
      ring_nf
  have hS1_val : ∑ u ∈ S₁, ((m : ℤ) - 4 * u) = (q : ℤ) * m - 2 * (q : ℤ) * (q + 1) := by
    have hbij : ∑ u ∈ S₁, ((m : ℤ) - 4 * u) = ∑ v ∈ Finset.range q, ((m : ℤ) - 4 * ((v : ℤ) + 1)) := by
      refine Finset.sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
      · intro u hu; simp only [S₁, mem_Icc, mem_range] at hu ⊢; omega
      · intro u₁ hu₁ u₂ hu₂ heq; simp only [S₁, mem_Icc] at hu₁ hu₂; omega
      · intro v hv; simp only [S₁, mem_Icc, mem_range] at hv ⊢; exact ⟨v + 1, by omega, by omega⟩
      · intro u hu
        simp only [S₁, mem_Icc] at hu
        have : ((u - 1 : ℕ) : ℤ) + 1 = (u : ℤ) := by omega
        rw [this]
    rw [hbij]
    have hlin : ∑ v ∈ Finset.range q, ((m : ℤ) - 4 * ((v : ℤ) + 1)) =
        (∑ _v ∈ Finset.range q, ((m : ℤ) - 4)) - 2 * ∑ v ∈ Finset.range q, (2 * (v : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hlin, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_two_mul_range]
    ring
  rw [hg0, hgS1, hgS2, hS1_val]
  have hmqr : (m : ℤ) = 4 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hqr
  have hid : 4 * ((m : ℤ) + ((q : ℤ) * m - 2 * q * (q + 1) + ((q : ℤ) * m - 2 * q * (q + 1)))) =
      (m : ℤ) ^ 2 + (r : ℤ) * (4 - r) := by
    rw [hmqr]
    ring
  rw [hid]
  have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
  have hr3 : (r : ℤ) ≤ 3 := by omega
  have hr_ge : (0 : ℤ) ≤ (r : ℤ) * (4 - r) := by nlinarith
  have hr_le : (r : ℤ) * (4 - r) ≤ 4 := by nlinarith [sq_nonneg ((r : ℤ) - 2)]
  exact ⟨by linarith, by linarith⟩

private lemma shift_val_cases {m s : ℕ} [NeZero m] (d : ZMod m) (hs : s < m) :
    (d.val + s < m ∧ (d + (s : ZMod m)).val = d.val + s) ∨
    (m ≤ d.val + s ∧ (d + (s : ZMod m)).val = d.val + s - m) := by
  have hd : d.val < m := ZMod.val_lt d
  have hv : (d + (s : ZMod m)).val = (d.val + s) % m := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt hs]
  by_cases h : d.val + s < m
  · left
    exact ⟨h, hv.trans (Nat.mod_eq_of_lt h)⟩
  · right
    refine ⟨by omega, hv.trans ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma gFun_shift_diff {m s : ℕ} [NeZero m] (d : ZMod m) (hs : s < m) :
    gFun d - gFun (d + (s : ZMod m)) ≤ 4 * (s : ℤ) := by
  have hd : d.val < m := ZMod.val_lt d
  dsimp only [gFun]
  rcases shift_val_cases d hs with ⟨hlt, heq⟩ | ⟨hle, heq⟩
  · have hcast : ((d + (s : ZMod m)).val : ℤ) = (d.val : ℤ) + s := by exact_mod_cast heq
    rw [hcast]
    omega
  · have hcast : ((d + (s : ZMod m)).val : ℤ) = (d.val : ℤ) + s - m := by
      rw [heq]; exact Nat.cast_sub hle
    rw [hcast]
    omega

private lemma pFun_bounds {m : ℕ} [NeZero m] (x d : ZMod m) :
    -(m : ℤ) ≤ pFun x d ∧ pFun x d ≤ (m : ℤ) := by
  have hd := ZMod.val_lt d
  have hx := ZMod.val_lt x
  dsimp only [pFun]
  split_ifs <;> constructor <;> omega

private lemma gFun_bounds {m : ℕ} [NeZero m] (d : ZMod m) :
    (0 : ℤ) ≤ gFun d ∧ gFun d ≤ (m : ℤ) := by
  have hd := ZMod.val_lt d
  dsimp only [gFun]
  constructor
  · exact le_max_left _ _
  · omega

private lemma pFun_shift_diff_good {m s L : ℕ} [NeZero m] (x d : ZMod m)
    (hsL : s < L) (hLm : L < m)
    (h1 : d.val + L < m) (h2 : ¬ (d.val < x.val ∧ x.val ≤ d.val + L)) :
    pFun x d - pFun x (d + (s : ZMod m)) ≤ 2 * (L : ℤ) := by
  have hval : (d + (s : ZMod m)).val = d.val + s := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (lt_trans hsL hLm), Nat.mod_eq_of_lt (by omega)]
  dsimp only [pFun]
  rw [hval]
  by_cases hdx : d.val < x.val
  · have hdsx : d.val + s < x.val := by omega
    rw [if_pos hdx, if_pos hdsx]
    push_cast
    omega
  · have hdsx : ¬ (d.val + s < x.val) := by omega
    rw [if_neg hdx, if_neg hdsx]
    push_cast
    omega

private lemma sum_h_shift_le {m L : ℕ} [NeZero m] {D : Finset (ZMod m)} (x : ZMod m)
    (hLm : L < m) {s : ℕ} (hsL : s < L) :
    let J₁ := D.filter (fun d => m - L ≤ d.val)
    let J₂ := D.filter (fun d => d.val < x.val ∧ x.val ≤ d.val + L)
    (∑ d ∈ D, hFun x d) - (∑ d ∈ D, hFun x (d + (s : ZMod m))) ≤
      64 * (L : ℤ) * (D.card : ℤ) + 32 * (m : ℤ) * ((J₁.card : ℤ) + (J₂.card : ℤ)) := by
  classical
  intro J₁ J₂
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ d ∈ D, hFun x d - hFun x (d + (s : ZMod m)) ≤
      64 * (L : ℤ) + (if d ∈ J₁ then 32 * (m : ℤ) else 0) +
        (if d ∈ J₂ then 32 * (m : ℤ) else 0) := by
    intro d hd
    have hg : gFun d - gFun (d + (s : ZMod m)) ≤ 4 * (s : ℤ) :=
      gFun_shift_diff d (lt_trans hsL hLm)
    have hp1 := pFun_bounds x d
    have hp2 := pFun_bounds x (d + (s : ZMod m))
    by_cases hJ1 : d ∈ J₁
    · rw [if_pos hJ1]
      have hnn : (0 : ℤ) ≤ if d ∈ J₂ then 32 * (m : ℤ) else 0 := by split_ifs <;> omega
      dsimp only [hFun]
      omega
    · by_cases hJ2 : d ∈ J₂
      · rw [if_neg hJ1, if_pos hJ2]
        dsimp only [hFun]
        omega
      · rw [if_neg hJ1, if_neg hJ2]
        have h1 : d.val + L < m := by
          have : ¬ (m - L ≤ d.val) := fun h' => hJ1 (mem_filter.mpr ⟨hd, h'⟩)
          omega
        have h2 : ¬ (d.val < x.val ∧ x.val ≤ d.val + L) :=
          fun h' => hJ2 (mem_filter.mpr ⟨hd, h'⟩)
        have hpd := pFun_shift_diff_good x d hsL hLm h1 h2
        dsimp only [hFun]
        omega
  calc
    ∑ d ∈ D, (hFun x d - hFun x (d + (s : ZMod m)))
        ≤ ∑ d ∈ D, (64 * (L : ℤ) + (if d ∈ J₁ then 32 * (m : ℤ) else 0) +
            (if d ∈ J₂ then 32 * (m : ℤ) else 0)) := Finset.sum_le_sum hpt
    _ = 64 * (L : ℤ) * (D.card : ℤ) + 32 * (m : ℤ) * (J₁.card : ℤ) +
          32 * (m : ℤ) * (J₂.card : ℤ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem]
          have hI1 : D ∩ J₁ = J₁ := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
          have hI2 : D ∩ J₂ = J₂ := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
          rw [hI1, hI2]
          ring
    _ = 64 * (L : ℤ) * (D.card : ℤ) + 32 * (m : ℤ) * ((J₁.card : ℤ) + (J₂.card : ℤ)) := by ring

private lemma sum_h_bounds {m : ℕ} [NeZero m] (x : ZMod m) (hm16 : 16 ≤ m) :
    0 ≤ ∑ u : ZMod m, hFun x u ∧
    ∑ u : ZMod m, hFun x u ≤ 2 * (m : ℤ) ^ 2 + 16 * (m : ℤ) + 8 := by
  have hSh_eq : ∑ u : ZMod m, hFun x u =
      16 * (∑ u : ZMod m, pFun x u) + 8 * (∑ u : ZMod m, gFun u) := by
    simp only [hFun, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsp := sum_p_eq m x
  have hsg := sum_g_bounds m
  have hxlt : (x.val : ℤ) < (m : ℤ) := by exact_mod_cast ZMod.val_lt x
  have hx0 : (0 : ℤ) ≤ x.val := Nat.cast_nonneg _
  have hm_z : (16 : ℤ) ≤ m := by exact_mod_cast hm16
  rw [hSh_eq, hsp]
  constructor <;> nlinarith

private lemma ht_sq_sum_le {m : ℕ} [NeZero m] (x : ZMod m) (hm20 : 20 ≤ m) :
    let S_h := ∑ u : ZMod m, hFun x u
    ∑ u : ZMod m, ((m : ℤ) * hFun x u - S_h) ^ 2 ≤ 729 * (m : ℤ) ^ 5 := by
  intro S_h
  have hSh : 0 ≤ S_h ∧ S_h ≤ 2 * (m : ℤ) ^ 2 + 16 * (m : ℤ) + 8 := sum_h_bounds x (by omega)
  have hm_z : (20 : ℤ) ≤ m := by exact_mod_cast hm20
  have hS3 : S_h ≤ 3 * (m : ℤ) ^ 2 := by nlinarith [hSh.2]
  have hpt : ∀ u : ZMod m, ((m : ℤ) * hFun x u - S_h) ^ 2 ≤ 729 * (m : ℤ) ^ 4 := by
    intro u
    have hpu := pFun_bounds x u
    have hgu := gFun_bounds u
    have hhu1 : -16 * (m : ℤ) ≤ hFun x u := by dsimp only [hFun]; omega
    have hhu2 : hFun x u ≤ 24 * (m : ℤ) := by dsimp only [hFun]; omega
    have htu1 : -27 * (m : ℤ) ^ 2 ≤ (m : ℤ) * hFun x u - S_h := by nlinarith
    have htu2 : (m : ℤ) * hFun x u - S_h ≤ 27 * (m : ℤ) ^ 2 := by nlinarith
    nlinarith
  calc
    ∑ u : ZMod m, ((m : ℤ) * hFun x u - S_h) ^ 2
        ≤ ∑ _u : ZMod m, (729 * (m : ℤ) ^ 4) := Finset.sum_le_sum fun u _ => hpt u
    _ = 729 * (m : ℤ) ^ 5 := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          ring

private lemma window_sum_upper {m L : ℕ} [NeZero m] {D : Finset (ZMod m)} (x : ZMod m)
    (hSidon : IsSidon (D : Set (ZMod m)))
    (hFull : ∀ z : ZMod m, z ≠ 0 → ∃ b ∈ D, ∃ c ∈ D, b - c = z)
    (hL_eq : L = 3000 * D.card) (hLm : L < m) (hm20 : 20 ≤ m) (hK : 1 ≤ D.card) :
    let S_h := ∑ u : ZMod m, hFun x u
    let ht : ZMod m → ℤ := fun u => (m : ℤ) * hFun x u - S_h
    2 * (∑ s ∈ Finset.range L, ∑ d ∈ D, ht (d + (s : ZMod m))) ≤
      (L : ℤ) * (m : ℤ) ^ 2 * (D.card : ℤ) := by
  intro S_h ht
  set B : ℤ := ∑ s ∈ Finset.range L, ∑ d ∈ D, ht (d + (s : ZMod m))
  have hht_sum : ∑ u : ZMod m, ht u = 0 := by
    simp only [ht, S_h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hht_sq : ∑ u : ZMod m, (ht u) ^ 2 ≤ 729 * (m : ℤ) ^ 5 := ht_sq_sum_le x hm20
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.range L) (fun s => ∑ d ∈ D, ht (d + (s : ZMod m)))
  rw [Finset.card_range] at hcs
  have hinj : Set.InjOn (fun s : ℕ => (s : ZMod m)) (Finset.range L : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    simp only [mem_coe, mem_range] at hs₁ hs₂
    have := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (lt_trans hs₁ hLm),
         ZMod.val_natCast_of_lt (lt_trans hs₂ hLm)] at this
  have hsub_sum : ∑ s ∈ Finset.range L, (∑ d ∈ D, ht (d + (s : ZMod m))) ^ 2 ≤
      ∑ s : ZMod m, (∑ d ∈ D, ht (d + s)) ^ 2 := by
    have himg : ∑ s ∈ (Finset.range L).image (fun s : ℕ => (s : ZMod m)),
        (∑ d ∈ D, ht (d + s)) ^ 2 =
        ∑ s ∈ Finset.range L, (∑ d ∈ D, ht (d + (s : ZMod m))) ^ 2 :=
      Finset.sum_image (f := fun s : ZMod m => (∑ d ∈ D, ht (d + s)) ^ 2) hinj
    rw [← himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun s => sq_nonneg _
  have hvar := variance_identity hSidon hFull ht hht_sum
  have hsq_nn : (0 : ℤ) ≤ ∑ u : ZMod m, (ht u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL_nn : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have hk_pos : (0 : ℤ) < D.card := by exact_mod_cast hK
  have hvar_le : ∑ s : ZMod m, (∑ d ∈ D, ht (d + s)) ^ 2 ≤
      (D.card : ℤ) * (729 * (m : ℤ) ^ 5) := by
    rw [hvar]
    have h1 : ((D.card : ℤ) - 1) * ∑ u : ZMod m, (ht u) ^ 2 ≤
        (D.card : ℤ) * ∑ u : ZMod m, (ht u) ^ 2 := by nlinarith
    have h2 : (D.card : ℤ) * ∑ u : ZMod m, (ht u) ^ 2 ≤
        (D.card : ℤ) * (729 * (m : ℤ) ^ 5) := mul_le_mul_of_nonneg_left hht_sq hk_pos.le
    linarith
  have hB_sq : B ^ 2 ≤ 729 * (L : ℤ) * (D.card : ℤ) * (m : ℤ) ^ 5 := by
    have h1 : (L : ℤ) * ∑ s ∈ Finset.range L, (∑ d ∈ D, ht (d + (s : ZMod m))) ^ 2 ≤
        (L : ℤ) * ((D.card : ℤ) * (729 * (m : ℤ) ^ 5)) :=
      mul_le_mul_of_nonneg_left (hsub_sum.trans hvar_le) hL_nn
    linarith
  by_contra! hgt
  have hm_eq := card_mul_sub_one_eq hSidon hFull
  have hm_le : (m : ℤ) ≤ (D.card : ℤ) ^ 2 := by nlinarith
  have hL_z : (L : ℤ) = 3000 * (D.card : ℤ) := by exact_mod_cast hL_eq
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have hL_pos : (0 : ℤ) < L := by linarith
  have htarget_pos : (0 : ℤ) < (L : ℤ) * (m : ℤ) ^ 2 * (D.card : ℤ) := by positivity
  have h4B2_gt : ((L : ℤ) * (m : ℤ) ^ 2 * (D.card : ℤ)) ^ 2 < (2 * B) ^ 2 := by nlinarith
  have hfactor : 2916 * (m : ℤ) ≤ (L : ℤ) * (D.card : ℤ) := by nlinarith
  have hcomp : 4 * (729 * (L : ℤ) * (D.card : ℤ) * (m : ℤ) ^ 5) ≤
      ((L : ℤ) * (m : ℤ) ^ 2 * (D.card : ℤ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hfactor
      (show (0 : ℤ) ≤ (L : ℤ) * (D.card : ℤ) * (m : ℤ) ^ 4 by positivity)
    linarith
  linarith

private lemma sidon_jump_card_le {m L k a : ℕ} [NeZero m] {D I : Finset (ZMod m)}
    (hSidon : IsSidon (D : Set (ZMod m))) (hID : I ⊆ D) (hLm : L < m)
    (hK : 10 ^ 11 ≤ k) (hL_eq : L = 3000 * k)
    (hI : ∀ d ∈ I, a ≤ d.val ∧ d.val < a + L) :
    1024 * (I.card : ℤ) ≤ (k : ℤ) := by
  have hsid := sidon_interval_card hSidon hID hLm hI
  by_contra! hbig
  have hI_ge2 : 2 ≤ I.card := by omega
  have hsid_z : (I.card : ℤ) * ((I.card : ℤ) - 1) ≤ 2 * (L : ℤ) := by
    have : (I.card : ℤ) * ((I.card - 1 : ℕ) : ℤ) ≤ 2 * (L : ℤ) := by exact_mod_cast hsid
    rwa [Nat.cast_sub (by omega)] at this
  have hk_z : (10 ^ 11 : ℤ) ≤ k := by exact_mod_cast hK
  have hL_z : (L : ℤ) = 3000 * (k : ℤ) := by exact_mod_cast hL_eq
  nlinarith

private lemma algebra_finish {m k L j1 j2 A S_h B : ℤ}
    (hk : 10 ^ 11 ≤ k) (hm_eq : m = k ^ 2 - k + 1) (hL_eq : L = 3000 * k)
    (hSh : S_h ≤ 2 * m ^ 2 + 16 * m + 8)
    (hj1 : 1024 * j1 ≤ k) (hj2 : 1024 * j2 ≤ k)
    (hB_le : 2 * B ≤ L * m ^ 2 * k)
    (hB_ge : L * (m * (A - (64 * L * k + 32 * m * (j1 + j2))) - k * S_h) ≤ B) :
    A ≤ 3 * m * k := by
  have hL_pos : 0 < L := by linarith
  have hm_pos : 0 < m := by nlinarith
  have hcomb : 2 * (m * (A - (64 * L * k + 32 * m * (j1 + j2))) - k * S_h) ≤ m ^ 2 * k := by
    nlinarith
  set E : ℤ := 64 * L * k + 32 * m * (j1 + j2)
  have h2mA : 2 * m * A ≤ m ^ 2 * k + 2 * k * S_h + 2 * m * E := by linarith
  have hE1 : 256 * L * k ≤ m * k := by
    have : 256 * L ≤ m := by nlinarith
    nlinarith
  have hE2 : 512 * (j1 + j2) ≤ k := by linarith
  have hE_le : 4 * E ≤ 2 * m * k := by
    have hmul : 128 * m * (j1 + j2) ≤ m * k := by nlinarith
    dsimp only [E]
    linarith
  have h2mE : 2 * m * E ≤ m ^ 2 * k - 32 * m * k - 16 * k := by
    have hE1' : 512 * L * k ≤ m * k := by
      have : 512 * L ≤ m := by nlinarith
      nlinarith
    have hmul' : 512 * m * (j1 + j2) ≤ m * k := by nlinarith
    have h4E : 4 * E ≤ m * k := by
      dsimp only [E]
      linarith
    have hm_large : 64 * m + 32 ≤ m ^ 2 := by nlinarith
    nlinarith
  have hfinal : 2 * m * A ≤ 6 * m ^ 2 * k := by nlinarith
  nlinarith

private lemma main_bound {m : ℕ} [NeZero m] (D : Finset (ZMod m)) (x : ZMod m)
    (hK : 10 ^ 11 ≤ D.card)
    (hSidon : IsSidon (D : Set (ZMod m)))
    (hFull : ∀ z : ZMod m, z ≠ 0 → ∃ b ∈ D, ∃ c ∈ D, b - c = z) :
    16 * (∑ d ∈ D, pFun x d) + 8 * (∑ d ∈ D, gFun d) ≤ 3 * (m : ℤ) * D.card := by
  classical
  have hgoal : 16 * (∑ d ∈ D, pFun x d) + 8 * (∑ d ∈ D, gFun d) = ∑ d ∈ D, hFun x d := by
    simp only [hFun, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hgoal]
  set k : ℕ := D.card
  set L : ℕ := 3000 * k
  have hm_eq : (m : ℤ) = (k : ℤ) ^ 2 - (k : ℤ) + 1 := card_mul_sub_one_eq hSidon hFull
  have hk_z : (10 ^ 11 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hK
  have hL_z : (L : ℤ) = 3000 * (k : ℤ) := by exact_mod_cast rfl
  have hm20 : 20 ≤ m := by
    have : (20 : ℤ) ≤ (m : ℤ) := by nlinarith
    exact_mod_cast this
  have hLm : L < m := by
    have : (L : ℤ) < (m : ℤ) := by nlinarith
    exact_mod_cast this
  let S_h : ℤ := ∑ u : ZMod m, hFun x u
  let ht : ZMod m → ℤ := fun u => (m : ℤ) * hFun x u - S_h
  let J₁ := D.filter (fun d => m - L ≤ d.val)
  let J₂ := D.filter (fun d => d.val < x.val ∧ x.val ≤ d.val + L)
  have hSh := sum_h_bounds x (by omega)
  have hB_le := window_sum_upper x hSidon hFull rfl hLm hm20 (by omega)
  have hJ1 : 1024 * (J₁.card : ℤ) ≤ (k : ℤ) := by
    refine sidon_jump_card_le hSidon (Finset.filter_subset _ _) hLm hK rfl (a := m - L) ?_
    intro d hd
    have hd1 : m - L ≤ d.val := (mem_filter.mp hd).2
    have hd2 : d.val < m := ZMod.val_lt d
    omega
  have hJ2 : 1024 * (J₂.card : ℤ) ≤ (k : ℤ) := by
    refine sidon_jump_card_le hSidon (Finset.filter_subset _ _) hLm hK rfl (a := x.val - L) ?_
    intro d hd
    have hd1 := (mem_filter.mp hd).2
    omega
  set A : ℤ := ∑ d ∈ D, hFun x d
  set E : ℤ := 64 * (L : ℤ) * (k : ℤ) + 32 * (m : ℤ) * ((J₁.card : ℤ) + (J₂.card : ℤ))
  have hB_ge : (L : ℤ) * ((m : ℤ) * (A - E) - (k : ℤ) * S_h) ≤
      ∑ s ∈ Finset.range L, ∑ d ∈ D, ht (d + (s : ZMod m)) := by
    have hterm : ∀ s ∈ Finset.range L,
        (m : ℤ) * (A - E) - (k : ℤ) * S_h ≤ ∑ d ∈ D, ht (d + (s : ZMod m)) := by
      intro s hs
      have hsh := sum_h_shift_le (D := D) x hLm (mem_range.mp hs)
      have hsum_ht : ∑ d ∈ D, ht (d + (s : ZMod m)) =
          (m : ℤ) * (∑ d ∈ D, hFun x (d + (s : ZMod m))) - (k : ℤ) * S_h := by
        simp only [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, k]
      have hm_pos : (0 : ℤ) ≤ m := Nat.cast_nonneg m
      rw [hsum_ht]
      nlinarith
    calc
      (L : ℤ) * ((m : ℤ) * (A - E) - (k : ℤ) * S_h)
          = ∑ _s ∈ Finset.range L, ((m : ℤ) * (A - E) - (k : ℤ) * S_h) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range L, ∑ d ∈ D, ht (d + (s : ZMod m)) := Finset.sum_le_sum hterm
  exact algebra_finish hk_z hm_eq hL_z hSh.2 hJ1 hJ2 hB_le hB_ge

end OMA.Erdos30R1H2R1H2

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H2_R1.H2 :=
  ⟨10 ^ 11, fun _ _ D x hK hSidon hFull =>
    OMA.Erdos30R1H2R1H2.main_bound D x hK hSidon hFull⟩
