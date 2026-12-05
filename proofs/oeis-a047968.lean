import OMAStatements.S_oeis_a047968
import Mathlib

-- Credit: @Carson1903

namespace ShortA047968
open Finset

private abbrev p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

private def P (k n : ℕ) : ℕ :=
  ((univ : Finset (Nat.Partition n)).filter fun μ => ∀ x ∈ μ.parts, k ≤ x).card

private def mkPart (l : List ℕ) (n : ℕ) (h0 : ∀ x ∈ l, 0 < x) (hs : l.sum = n) : Nat.Partition n :=
  ⟨l, fun h => h0 _ (Multiset.mem_coe.mp h), by simpa using hs⟩

private lemma P_one (n : ℕ) : P 1 n = p n := by
  classical
  simp only [P, p, ← card_univ]; congr 1; ext μ
  simp only [mem_filter, mem_univ, true_and, iff_true]; exact fun x hx => μ.parts_pos hx

private lemma P_mono {k₁ k₂ n : ℕ} (h : k₁ ≤ k₂) : P k₂ n ≤ P k₁ n :=
  card_le_card fun _ hμ => mem_filter.mpr ⟨mem_univ _, fun x hx => h.trans ((mem_filter.mp hμ).2 x hx)⟩

private lemma P_rec {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : P k n = P k (n - k) + P (k + 1) n := by
  classical
  let S := (univ : Finset (Nat.Partition n)).filter fun μ => ∀ x ∈ μ.parts, k ≤ x
  change S.card = _
  rw [← card_filter_add_card_filter_not (s := S) (p := fun μ => k ∈ μ.parts)]
  congr 1
  · refine card_bij (fun μ hμ =>
      ⟨μ.parts.erase k, fun h => μ.parts_pos (Multiset.mem_of_mem_erase h), by
        have hs := Multiset.sum_erase (mem_filter.mp hμ).2; rw [μ.parts_sum] at hs; omega⟩) ?_ ?_ ?_
    · exact fun μ hμ => mem_filter.mpr ⟨mem_univ _, fun x hx =>
        (mem_filter.mp (mem_filter.mp hμ).1).2 x (Multiset.mem_of_mem_erase hx)⟩
    · intro μ₁ h₁ μ₂ h₂ heq
      have her : μ₁.parts.erase k = μ₂.parts.erase k := congrArg Nat.Partition.parts heq
      ext : 1; rw [← Multiset.cons_erase (mem_filter.mp h₁).2, ← Multiset.cons_erase (mem_filter.mp h₂).2, her]
    · intro ν hν
      refine ⟨⟨k ::ₘ ν.parts, fun h => by rcases Multiset.mem_cons.mp h with rfl | h; omega; exact ν.parts_pos h,
        by simp [ν.parts_sum]; omega⟩, ?_, by ext : 1; simp⟩
      simp only [S, mem_filter, mem_univ, true_and, Multiset.mem_cons, true_or, and_true]
      intro x hx; rcases hx with rfl | hx; exact le_rfl; exact (mem_filter.mp hν).2 x hx
  · congr 1; ext μ; simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hge, hn⟩ x hx => by have := hge x hx; have : x ≠ k := fun h => hn (h ▸ hx); omega,
      fun h => ⟨fun x hx => by have := h x hx; omega, fun hk' => by have := h k hk'; omega⟩⟩

private lemma p_zero : p 0 = 1 := by
  have : Unique (Nat.Partition 0) := ⟨⟨⟨0, by simp, by simp⟩⟩, fun μ => by
    ext : 1; by_contra hne; obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 := Multiset.le_sum_of_mem hx; have h2 := μ.parts_pos hx; rw [μ.parts_sum] at h1; omega⟩
  exact Fintype.card_unique

private lemma P_self {k : ℕ} (hk : 1 ≤ k) : P k k ≤ 1 := by
  refine card_le_one.mpr fun μ₁ h₁ μ₂ h₂ => ?_
  have hu : ∀ μ : Nat.Partition k, (∀ x ∈ μ.parts, k ≤ x) → μ.parts = {k} := fun μ hge => by
    have hne : μ.parts ≠ 0 := fun h => by have hs := μ.parts_sum; simp [h] at hs; omega
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hxk : x = k := by have h1 := Multiset.le_sum_of_mem hx; have h2 := hge x hx; rw [μ.parts_sum] at h1; omega
    subst hxk
    have her : μ.parts.erase x = 0 := by
      by_contra he; obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero he
      have h1 := Multiset.sum_erase hx; have h2 := Multiset.le_sum_of_mem hy
      have h3 := μ.parts_pos (Multiset.mem_of_mem_erase hy); rw [μ.parts_sum] at h1; omega
    rw [← Multiset.cons_erase hx, her]; rfl
  ext : 1; rw [hu μ₁ (mem_filter.mp h₁).2, hu μ₂ (mem_filter.mp h₂).2]

private lemma p_one : p 1 = 1 :=
  le_antisymm (P_one 1 ▸ P_self le_rfl) (Fintype.card_pos_iff.mpr ⟨mkPart [1] 1 (by decide) rfl⟩)

private lemma P_le_p (d : ℕ) : ∀ k, 2 ≤ k → P k (k + d) ≤ p d := by
  induction d with
  | zero => intro k hk; simpa [p_zero] using P_self (by omega : 1 ≤ k)
  | succ d ih =>
    intro k hk
    have h1 := P_rec (k := k) (n := k + (d + 1)) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 : P k (d + 1) ≤ P 2 (d + 1) := P_mono hk
    have h3 : P (k + 1) (k + (d + 1)) ≤ p d := by
      rw [show k + (d + 1) = (k + 1) + d by omega]; exact ih (k + 1) (by omega)
    have h4 : p (d + 1) = p d + P 2 (d + 1) := by
      simpa [P_one] using P_rec (k := 1) (n := d + 1) le_rfl (by omega)
    omega

private lemma p_le_add (r : ℕ) : p (r + 2) ≤ p (r + 1) + p r := by
  have h1 : p (r + 2) = p (r + 1) + P 2 (r + 2) := by simpa [P_one] using P_rec (k := 1) (n := r + 2) le_rfl (by omega)
  have h2 : P 2 (r + 2) ≤ p r := by simpa [add_comm] using P_le_p r 2 le_rfl
  omega

private lemma P2_mono {n : ℕ} (hn : 2 ≤ n) : P 2 n ≤ P 2 (n + 1) := by
  classical
  have hne : ∀ μ : Nat.Partition n, μ.parts.toFinset.Nonempty := fun μ => by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    have h0 : μ.parts = 0 := Multiset.toFinset_eq_empty.mp h
    have hs := μ.parts_sum; simp [h0] at hs; omega
  let mP (μ : Nat.Partition n) : ℕ := μ.parts.toFinset.max' (hne μ)
  have hm (μ : Nat.Partition n) : mP μ ∈ μ.parts := Multiset.mem_toFinset.mp (max'_mem _ _)
  have hge (μ : Nat.Partition n) {x : ℕ} (hx : x ∈ μ.parts) : x ≤ mP μ := le_max' _ x (Multiset.mem_toFinset.mpr hx)
  refine card_le_card_of_injOn (fun μ =>
    ⟨(mP μ + 1) ::ₘ μ.parts.erase (mP μ),
      fun h => by rcases Multiset.mem_cons.mp h with rfl | h; omega; exact μ.parts_pos (Multiset.mem_of_mem_erase h),
      by have hs := Multiset.sum_erase (hm μ); rw [μ.parts_sum] at hs; simp; omega⟩) ?_ ?_
  · intro μ hμ; simp only [mem_coe, mem_filter, mem_univ, true_and]
    intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · have := (mem_filter.mp hμ).2 _ (hm μ); omega
    · exact (mem_filter.mp hμ).2 x (Multiset.mem_of_mem_erase hx)
  · intro μ₁ _ μ₂ _ heq
    have hp : (mP μ₁ + 1) ::ₘ μ₁.parts.erase (mP μ₁) = (mP μ₂ + 1) ::ₘ μ₂.parts.erase (mP μ₂) :=
      congrArg Nat.Partition.parts heq
    have hle : ∀ a b : Nat.Partition n,
        (mP a + 1) ::ₘ a.parts.erase (mP a) = (mP b + 1) ::ₘ b.parts.erase (mP b) → mP a ≤ mP b := fun a b h => by
      rcases Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self _ _) with h | h
      · omega
      · have := hge b (Multiset.mem_of_mem_erase h); omega
    have hmeq : mP μ₁ = mP μ₂ := le_antisymm (hle μ₁ μ₂ hp) (hle μ₂ μ₁ hp.symm)
    rw [hmeq] at hp
    ext : 1; rw [← Multiset.cons_erase (hm μ₁), hmeq, (Multiset.cons_inj_right _).mp hp, Multiset.cons_erase (hm μ₂)]

private lemma sum_p_le_P2_odd (r : ℕ) :
    (∑ t ∈ range r, p t) ≤
      ((univ : Finset (Nat.Partition (2 * r + 1))).filter fun μ =>
        (∀ x ∈ μ.parts, 2 ≤ x) ∧ (μ.parts.filter Odd).card = 1).card := by
  classical
  have hmul2 : ∀ s : Multiset ℕ, (s.map (2 * ·)).sum = 2 * s.sum := fun s => by
    induction s using Multiset.induction <;> simp_all [mul_add]
  let f : (Σ t : Fin r, Nat.Partition t.1) → Nat.Partition (2 * r + 1) := fun ⟨t, μ⟩ =>
    ⟨(2 * r + 1 - 2 * t.1) ::ₘ μ.parts.map (2 * ·),
      fun h => by
        rcases Multiset.mem_cons.mp h with rfl | h; omega
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h; have := μ.parts_pos hx; omega,
      by rw [Multiset.sum_cons, hmul2, μ.parts_sum]; omega⟩
  have hodd (t : Fin r) (μ : Nat.Partition t.1) : ((f ⟨t, μ⟩).parts.filter Odd) = {2 * r + 1 - 2 * t.1} := by
    change Multiset.filter Odd ((2 * r + 1 - 2 * t.1) ::ₘ μ.parts.map (2 * ·)) = _
    rw [Multiset.filter_cons_of_pos _ ⟨r - t.1, by omega⟩,
      Multiset.filter_eq_nil.mpr fun y hy => by obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy; exact Nat.not_odd_iff_even.mpr ⟨x, by omega⟩]; rfl
  have hinj : Function.Injective f := by
    rintro ⟨t₁, μ₁⟩ ⟨t₂, μ₂⟩ heq
    have hq : ({2 * r + 1 - 2 * t₁.1} : Multiset ℕ) = {2 * r + 1 - 2 * t₂.1} := by rw [← hodd t₁ μ₁, ← hodd t₂ μ₂, heq]
    have ht : t₁ = t₂ := Fin.ext (by
      have h1 : 2 * r + 1 - 2 * t₁.1 = 2 * r + 1 - 2 * t₂.1 := by simpa using hq
      omega)
    subst ht
    have hμ : μ₁ = μ₂ := by
      ext : 1; exact Multiset.map_injective (fun _ _ h => by omega)
        ((Multiset.cons_inj_right _).mp (congrArg Nat.Partition.parts heq))
    rw [hμ]
  calc ∑ t ∈ range r, p t
      = ∑ t : Fin r, p t.1 := (Fin.sum_univ_eq_sum_range p r).symm
    _ = Fintype.card (Σ t : Fin r, Nat.Partition t.1) := (Fintype.card_sigma).symm
    _ = (univ.image f).card := by rw [card_image_of_injective _ hinj, card_univ]
    _ ≤ _ := card_le_card fun ν hν => by
      obtain ⟨⟨t, μ⟩, _, rfl⟩ := mem_image.mp hν
      refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_, by rw [hodd]; simp⟩
      rcases Multiset.mem_cons.mp hx with rfl | hx; omega
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx; have := μ.parts_pos hy; omega

private lemma card_of_lists {n : ℕ} (Q : Nat.Partition n → Prop) [DecidablePred Q]
    (ls : List (List ℕ)) (hnd : ls.Pairwise fun a b => a.any (fun x => a.count x != b.count x) = true)
    (hok : ∀ l ∈ ls, ∃ h0 hs, Q (mkPart l n h0 hs)) :
    ls.length ≤ (univ.filter Q).card := by
  classical
  choose h0 hs hQ using fun (i : Fin ls.length) => hok (ls.get i) (List.get_mem _ _)
  let g : Fin ls.length → Nat.Partition n := fun i => mkPart (ls.get i) n (h0 i) (hs i)
  have hinj : Function.Injective g := fun i j hij => by
    by_contra hne
    have hperm : (ls.get i).Perm (ls.get j) := Multiset.coe_eq_coe.mp (congrArg Nat.Partition.parts hij)
    have hp := List.pairwise_iff_get.mp hnd
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · obtain ⟨x, _, hx⟩ := List.any_eq_true.mp (hp i j hlt); exact bne_iff_ne.mp hx (hperm.count_eq x)
    · obtain ⟨x, _, hx⟩ := List.any_eq_true.mp (hp j i hgt); exact bne_iff_ne.mp hx (hperm.symm.count_eq x)
  calc ls.length = (univ.image g).card := by rw [card_image_of_injective _ hinj, card_fin]
    _ ≤ (univ.filter Q).card := card_le_card fun _ h => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact mem_filter.mpr ⟨mem_univ _, hQ i⟩

private lemma step_lt {m : ℕ} (hm : 7 ≤ m) :
    (∑ d ∈ m.divisors, p d) < ∑ d ∈ (m + 1).divisors, p d := by
  classical
  have hpm : p (m + 1) = p m + P 2 (m + 1) := by simpa [P_one] using P_rec (k := 1) (n := m + 1) le_rfl (by omega)
  have hm1 : p m + P 2 (m + 1) + 1 ≤ ∑ d ∈ (m + 1).divisors, p d := by
    have hle := sum_le_sum_of_subset (f := p) (show ({1, m + 1} : Finset ℕ) ⊆ (m + 1).divisors from
      fun x hx => by rcases mem_insert.mp hx with rfl | hx
                     · exact Nat.one_mem_divisors.mpr (by omega)
                     · rw [mem_singleton.mp hx]; exact Nat.mem_divisors_self _ (by omega))
    rw [sum_pair (by omega : 1 ≠ m + 1), p_one, hpm] at hle; omega
  have hds : ∑ d ∈ m.divisors, p d = p m + ∑ d ∈ m.properDivisors, p d := by
    rw [← Nat.cons_self_properDivisors (by omega : m ≠ 0), sum_cons]
  have h2le : p 2 ≤ 2 := by have h : p 2 ≤ p 1 + p 0 := p_le_add 0; rw [p_zero, p_one] at h; omega
  have h3le : p 3 ≤ 3 := by have h : p 3 ≤ p 2 + p 1 := p_le_add 1; rw [p_one] at h; omega
  have h4le : p 4 ≤ 5 := by have h : p 4 ≤ p 3 + p 2 := p_le_add 2; omega
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hmr : m = 2 * r := by omega
    have hsum : (∑ t ∈ range r, p t) ≤ P 2 (m + 1) :=
      (sum_p_le_P2_odd r).trans (by rw [hmr]; exact card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩)
    by_cases hr7 : 7 ≤ r
    · have hsub : m.properDivisors.erase r ⊆ range (r - 2) := fun x hx => by
        obtain ⟨hne, hmem⟩ := mem_erase.mp hx
        obtain ⟨⟨q, hq⟩, hlt⟩ := Nat.mem_properDivisors.mp hmem
        have hq3 : 3 ≤ q := by by_contra h; interval_cases q <;> omega
        have : 3 * x ≤ 2 * r := by nlinarith
        exact mem_range.mpr (by omega)
      have hrg : ∑ t ∈ range r, p t = (∑ t ∈ range (r - 2), p t) + p (r - 2) + p (r - 1) := by
        conv_lhs => rw [show r = (r - 2) + 1 + 1 by omega, sum_range_succ, sum_range_succ]
        simp [show r - 2 + 1 = r - 1 by omega]
      have hpr : p r ≤ p (r - 1) + p (r - 2) := by
        simpa [show r - 2 + 2 = r by omega, show r - 2 + 1 = r - 1 by omega] using p_le_add (r - 2)
      have hrm : r ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨2, by omega⟩, by omega⟩
      have hsp := (add_sum_erase m.properDivisors p hrm).symm
      have hle1 := sum_le_sum_of_subset (f := p) hsub
      omega
    · have : r = 4 ∨ r = 5 ∨ r = 6 := by omega
      rcases this with rfl | rfl | rfl
      · have hm8 : m = 8 := by omega
        subst hm8
        have h9 : p 1 + p 3 + p (8 + 1) ≤ ∑ d ∈ (8 + 1 : ℕ).divisors, p d := by
          have := sum_le_sum_of_subset (f := p) (show ({1, 3, 8 + 1} : Finset ℕ) ⊆ (8 + 1 : ℕ).divisors by decide)
          rw [sum_insert (by decide), sum_pair (by decide)] at this; omega
        have hp3 : 1 ≤ p 3 := Fintype.card_pos_iff.mpr ⟨mkPart [3] 3 (by decide) rfl⟩
        have h4add : p 4 ≤ p 3 + p 2 := p_le_add 2
        have h4s : ∑ t ∈ range 4, p t = p 0 + p 1 + p 2 + p 3 := by simp [sum_range_succ, add_assoc]
        have hd8 : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
        rw [hd8, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at *
        rw [p_zero, p_one] at h4s; omega
      · have hm10 : m = 10 := by omega
        subst hm10
        have h5le : p 5 ≤ p 4 + p 3 := p_le_add 3
        have h5s : ∑ t ∈ range 5, p t = p 0 + p 1 + p 2 + p 3 + p 4 := by simp [sum_range_succ, add_assoc]
        have hd10 : (10 : ℕ).properDivisors = {1, 2, 5} := by decide
        rw [hd10, sum_insert (by decide), sum_pair (by decide)] at hds
        omega
      · have hm12 : m = 12 := by omega
        subst hm12
        have h6le : p 6 ≤ p 5 + p 4 := p_le_add 4
        let A := (univ : Finset (Nat.Partition 13)).filter fun μ => (∀ x ∈ μ.parts, 2 ≤ x) ∧ (μ.parts.filter Odd).card = 1
        let B := (univ : Finset (Nat.Partition 13)).filter fun μ => (∀ x ∈ μ.parts, 2 ≤ x) ∧ (μ.parts.filter Odd).card = 3
        have hB : 4 ≤ B.card := card_of_lists (n := 13) _
          [[7, 3, 3], [5, 5, 3], [5, 3, 3, 2], [3, 3, 3, 4]] (by decide)
          fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl | rfl | rfl <;>
              exact ⟨by decide, rfl, fun x hx => by simp [mkPart] at hx; omega, by
                change (Multiset.filter Odd ((_ : List ℕ) : Multiset ℕ)).card = 3
                rw [Multiset.filter_coe, Multiset.coe_card]; simp [Nat.odd_iff]⟩
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB => by
          have := (mem_filter.mp hA).2.2; have := (mem_filter.mp hB).2.2; omega
        have hsub : A ∪ B ⊆ (univ : Finset (Nat.Partition 13)).filter fun μ => ∀ x ∈ μ.parts, 2 ≤ x :=
          union_subset (fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩)
            (fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩)
        have hA : (∑ t ∈ range 6, p t) ≤ A.card := sum_p_le_P2_odd 6
        have hAB : A.card + B.card ≤ P 2 13 := by rw [← card_union_of_disjoint hdisj]; exact card_le_card hsub
        have h6s : ∑ t ∈ range 6, p t = p 0 + p 1 + p 2 + p 3 + p 4 + p 5 := by simp [sum_range_succ, add_assoc]
        have hd12 : (12 : ℕ).properDivisors = {1, 2, 3, 4, 6} := by decide
        rw [hd12, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at hds
        have hP13 : P 2 (12 + 1) = P 2 13 := rfl
        rw [p_zero] at h6s; omega
  · by_cases hr4 : 4 ≤ r
    · have hsub : m.properDivisors ⊆ range r := fun x hx => by
        obtain ⟨⟨q, hq⟩, hlt⟩ := Nat.mem_properDivisors.mp hx
        have hq3 : 3 ≤ q := by by_contra h; interval_cases q <;> omega
        have : 3 * x ≤ 2 * r + 1 := by nlinarith
        exact mem_range.mpr (by omega)
      have hle1 := sum_le_sum_of_subset (f := p) hsub
      have hle2 : ∑ t ∈ range r, p t ≤ P 2 (m + 1) :=
        ((sum_p_le_P2_odd r).trans (card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩)).trans
          (by rw [hr]; exact P2_mono (by omega))
      omega
    · have hm7 : m = 7 := by omega
      subst hm7
      have hd7 : (7 : ℕ).properDivisors = {1} := by decide
      have hP28 : 1 ≤ P 2 8 := Finset.card_pos.mpr ⟨mkPart [8] 8 (by decide) rfl, by simp [mkPart]⟩
      rw [hd7, sum_singleton, p_one] at hds
      have hP8 : P 2 (7 + 1) = P 2 8 := rfl
      omega

end ShortA047968

theorem OMA.solution : type_of% @OMA.S_oeis_a047968.main := by
  intro m n hm hmn
  induction n, hmn using Nat.le_induction with
  | base => exact ShortA047968.step_lt hm
  | succ k hk ih => exact ih.trans (ShortA047968.step_lt (by omega))
