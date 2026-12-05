import OMAStatements.S_mo_332167

/-! Halton toolkit (lean-lib/Halton.lean, built for mo-328751), copied verbatim below. -/

/-
# Halton sequences: radical inverse, b-adic boxes, Halton's discrepancy bound

Toolkit for low-discrepancy sampling (lean-lib ROADMAP #8; built for mo-328751, 2026-11-30).

* `radInv b n`: the base-`b` radical inverse `φ_b(n) = ∑ dⱼ b^(-j-1)` (digits of `n` reflected in the
  radix point), defined as `Nat.ofDigits (1/b) (Nat.digits b n) / b`, with the recursion `radInv_rec`,
  the range `[0, 1)`, the digit split `radInv_split`, injectivity, and `pow_mul_radInv_nat`
  (`b^j φ_b(m)` is the `j`-digit reversal of `m < b^j`, a natural number).
* `floor_radInv_eq_iff`: `φ_b(n)` lies in the `b`-adic interval `[c/b^j, (c+1)/b^j)` iff `n` lies in one
  residue class modulo `b^j`.
* Counting: residue classes in windows of `N` consecutive integers (`card_mod_window`), the Chinese
  remainder theorem in residue form (`crt_residue`), elementary boxes of a Halton sequence with pairwise
  coprime bases (`card_elementary_box`: count within 2 of `N · volume` in every window), slabs
  (`card_slab`), and the expansion of products of signed sums of elementary indicators (`prod_expand`).
* One-dimensional `b`-adic decomposition: `[0, β/b^m)` as at most `(b-1)m + 1` disjoint `b`-adic intervals
  (`digit_decomp`), its signed version for `[α, β)` (`coord_decomp`), and truncation errors
  (`ind_lt_approx`, `floor_div_approx`, `coord_error`).
* `abs_prod_sub_prod_le`: `|∏ f − ∏ g| ≤ ∑ |f − g|` for factors of absolute value at most 1.
* Halton's theorem (1960): `box_error` (explicit error `2 ∏ₖ 2((bₖ−1)mₖ+1) + 8s` at levels with
  `N ≤ bₖ^mₖ`) and `halton_discrepancy`: for pairwise coprime bases `bₖ ≥ 2`, every block of `N ≥ 2`
  consecutive Halton points and every box `∏ [lo k, hi k)` in `[0,1]^s` satisfy
  `|#/N − vol| ≤ constC b · (log N)^s / N` (extreme discrepancy, uniform in the starting index).

`import Mathlib` only; no `sorry`. The accepted proof `proofs/mo-328751.lean` is this file plus the
statement adapter.
-/

namespace Halton

open Finset

/-! ## Radical inverse -/

/-- The radical inverse of `n` in base `b`: with digits `n = ∑ dⱼ bʲ`, it is `∑ dⱼ b^(-j-1)`. -/
noncomputable def radInv (b n : ℕ) : ℝ :=
  Nat.ofDigits ((b : ℝ)⁻¹) (Nat.digits b n) / b

theorem radInv_zero (b : ℕ) : radInv b 0 = 0 := by
  simp [radInv, Nat.ofDigits]

theorem radInv_rec {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    radInv b n = (((n % b : ℕ) : ℝ) + radInv b (n / b)) / b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [radInv, Nat.ofDigits]
  · unfold radInv
    rw [Nat.digits_def' (by omega) hn]
    simp only [Nat.ofDigits]
    ring

theorem radInv_nonneg {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : 0 ≤ radInv b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [radInv, Nat.ofDigits]
    · rw [radInv_rec hb]
      have h := ih (n / b) (Nat.div_lt_self hn (by omega))
      exact div_nonneg (add_nonneg (Nat.cast_nonneg _) h) (Nat.cast_nonneg _)

theorem radInv_lt_one {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : radInv b n < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [radInv, Nat.ofDigits]
    · rw [radInv_rec hb]
      have h1 := ih (n / b) (Nat.div_lt_self hn (by omega))
      have h3 : n % b + 1 ≤ b := Nat.mod_lt _ (by omega)
      have h2 : ((n % b : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h3
      have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      rw [div_lt_one hb']
      linarith

theorem radInv_split {b : ℕ} (hb : 2 ≤ b) (j n : ℕ) :
    radInv b n = radInv b (n % b ^ j) + radInv b (n / b ^ j) / (b : ℝ) ^ j := by
  induction j generalizing n with
  | zero => simp [Nat.mod_one, radInv_zero]
  | succ j ih =>
      have hmod : (n % b ^ (j + 1)) % b = n % b := by
        apply Nat.mod_mod_of_dvd
        exact ⟨b ^ j, pow_succ' b j⟩
      have hdiv : (n % b ^ (j + 1)) / b = (n / b) % b ^ j := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have hquot : n / b ^ (j + 1) = n / b / b ^ j := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      rw [radInv_rec hb n, radInv_rec hb (n % b ^ (j + 1)),
        hmod, hdiv, hquot, ih (n / b), pow_succ]
      ring

/-- For `m < b ^ j`, `b ^ j * radInv b m` is a natural number below `b ^ j`. -/
theorem pow_mul_radInv_nat {b : ℕ} (hb : 2 ≤ b) (j m : ℕ) (hm : m < b ^ j) :
    (b : ℝ) ^ j * radInv b m = (⌊(b : ℝ) ^ j * radInv b m⌋₊ : ℝ) ∧
      ⌊(b : ℝ) ^ j * radInv b m⌋₊ < b ^ j := by
  have hbpos : 0 < b := by omega
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hbpos
  induction j generalizing m with
  | zero =>
      have hm0 : m = 0 := by simpa using hm
      subst m
      simp [radInv_zero]
  | succ j ih =>
      have hdiv : m / b < b ^ j := by
        apply (Nat.div_lt_iff_lt_mul hbpos).2
        simpa [pow_succ] using hm
      obtain ⟨hq, _⟩ := ih (m / b) hdiv
      let q : ℕ := b ^ j * (m % b) + ⌊(b : ℝ) ^ j * radInv b (m / b)⌋₊
      have heq : (b : ℝ) ^ (j + 1) * radInv b m = (q : ℝ) := by
        calc
          (b : ℝ) ^ (j + 1) * radInv b m =
              (b : ℝ) ^ j * (m % b : ℕ) +
                (b : ℝ) ^ j * radInv b (m / b) := by
                  rw [radInv_rec hb, pow_succ]
                  field_simp
                  <;> ring
          _ = (q : ℝ) := by
            simp only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
            exact congrArg (fun x : ℝ => (b : ℝ) ^ j * (m % b : ℕ) + x) hq
      rw [heq, Nat.floor_natCast]
      refine ⟨rfl, ?_⟩
      have hlt := mul_lt_mul_of_pos_left (radInv_lt_one hb m) (pow_pos hbR (j + 1))
      have hqbound : (q : ℝ) < (b : ℝ) ^ (j + 1) := by
        simpa only [mul_one, heq] using hlt
      exact_mod_cast hqbound

theorem radInv_injective {b : ℕ} (hb : 2 ≤ b) : Function.Injective (radInv b) := by
  have hbpos : 0 < b := by omega
  have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hbpos)
  have hmul (n : ℕ) :
      (b : ℝ) * radInv b n = (n % b : ℕ) + radInv b (n / b) := by
    calc
      (b : ℝ) * radInv b n = radInv b n * b := mul_comm _ _
      _ = (n % b : ℕ) + radInv b (n / b) :=
        (eq_div_iff hbne).mp (radInv_rec hb n)
  have hfloor (n : ℕ) : ⌊(b : ℝ) * radInv b n⌋₊ = n % b := by
    apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg b) (radInv_nonneg hb n))).2
    rw [hmul n]
    constructor
    · linarith [radInv_nonneg hb (n / b)]
    · linarith [radInv_lt_one hb (n / b)]
  have hbound : ∀ j m m' : ℕ, m < b ^ j → m' < b ^ j →
      radInv b m = radInv b m' → m = m' := by
    intro j
    induction j with
    | zero =>
        intro m m' hm hm' heq
        simp only [pow_zero] at hm hm'
        omega
    | succ j ih =>
        intro m m' hm hm' heq
        have hmod : m % b = m' % b := by
          rw [← hfloor m, ← hfloor m', heq]
        have htail : radInv b (m / b) = radInv b (m' / b) := by
          have h := hmul m
          have h' := hmul m'
          rw [heq, hmod] at h
          linarith
        have hmdiv : m / b < b ^ j := by
          apply (Nat.div_lt_iff_lt_mul hbpos).2
          simpa only [pow_succ] using hm
        have hmdiv' : m' / b < b ^ j := by
          apply (Nat.div_lt_iff_lt_mul hbpos).2
          simpa only [pow_succ] using hm'
        have hdiv := ih (m / b) (m' / b) hmdiv hmdiv' htail
        have h := Nat.div_add_mod m b
        have h' := Nat.div_add_mod m' b
        rw [hdiv, hmod] at h
        omega
  intro m m' heq
  have hpow : m + m' + 1 < b ^ (m + m' + 1) := Nat.lt_pow_self (by omega)
  exact hbound (m + m' + 1) m m' (by omega) (by omega) heq

/-- The `b`-adic interval of level `j` and index `c < b ^ j` is hit by exactly one residue class
modulo `b ^ j`. -/
theorem floor_radInv_eq_iff {b : ℕ} (hb : 2 ≤ b) (j c : ℕ) (hc : c < b ^ j) :
    ∃ r < b ^ j, ∀ n : ℕ, ⌊(b : ℝ) ^ j * radInv b n⌋₊ = c ↔ n % b ^ j = r := by
  have hbpos : 0 < b := by omega
  have hpow : 0 < (b : ℝ) ^ j := pow_pos (by exact_mod_cast hbpos) j
  have hpowne : (b : ℝ) ^ j ≠ 0 := ne_of_gt hpow
  have hnatpow : 0 < b ^ j := pow_pos hbpos j
  let q : ℕ → ℕ := fun m => ⌊(b : ℝ) ^ j * radInv b m⌋₊
  have hq : ∀ m, m < b ^ j →
      (b : ℝ) ^ j * radInv b m = (q m : ℝ) ∧ q m < b ^ j := by
    intro m hm
    exact pow_mul_radInv_nat hb j m hm
  have hqi : ∀ m k, m < b ^ j → k < b ^ j → q m = q k → m = k := by
    intro m k hm hk hmk
    apply radInv_injective hb
    apply mul_left_cancel₀ hpowne
    calc
      (b : ℝ) ^ j * radInv b m = (q m : ℝ) := (hq m hm).1
      _ = (q k : ℝ) := by rw [hmk]
      _ = (b : ℝ) ^ j * radInv b k := (hq k hk).1.symm
  let f : Fin (b ^ j) → Fin (b ^ j) := fun m => ⟨q m, (hq m m.isLt).2⟩
  have hfi : Function.Injective f := by
    intro m k hmk
    apply Fin.ext
    exact hqi m k m.isLt k.isLt (congrArg Fin.val hmk)
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hfi ⟨c, hc⟩
  have hrc : q r = c := congrArg Fin.val hr
  refine ⟨r, r.isLt, ?_⟩
  intro n
  have hm : n % b ^ j < b ^ j := Nat.mod_lt n hnatpow
  have hsplit : (b : ℝ) ^ j * radInv b n =
      (b : ℝ) ^ j * radInv b (n % b ^ j) + radInv b (n / b ^ j) := by
    rw [radInv_split hb j n]
    field_simp
    <;> ring
  have hfloor : ⌊(b : ℝ) ^ j * radInv b n⌋₊ = q (n % b ^ j) := by
    apply (Nat.floor_eq_iff (mul_nonneg (le_of_lt hpow) (radInv_nonneg hb n))).2
    rw [hsplit, (hq (n % b ^ j) hm).1]
    have hzero := radInv_nonneg hb (n / b ^ j)
    have hone := radInv_lt_one hb (n / b ^ j)
    constructor <;> linarith
  rw [hfloor, ← hrc]
  constructor
  · exact hqi _ _ hm r.isLt
  · intro h
    rw [h]

/-! ## Counting residue classes -/

/-- A residue class in a window of `N` consecutive integers. -/
theorem card_mod_window {M : ℕ} (hM : 0 < M) {r : ℕ} (hr : r < M) (t N : ℕ) :
    |(((Ico t (t + N)).filter (fun i => i % M = r)).card : ℝ) - (N : ℝ) / M| ≤ 2 := by
  have hpos : (0 : ℚ) < M := by exact_mod_cast hM
  let a : ℚ := ((t : ℚ) - r) / M
  let b : ℚ := ((t + N : ℕ) - (r : ℚ)) / M
  have hab : a ≤ b := by
    dsimp [a, b]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact sub_le_sub_right (by exact_mod_cast Nat.le_add_right t N) _
  have hc := Nat.Ico_filter_modEq_card t (t + N) hM r
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hr] at hc
  have hceil : 0 ≤ ⌈b⌉ - ⌈a⌉ := sub_nonneg.mpr (Int.ceil_mono hab)
  change (((Ico t (t + N)).filter (fun i => i % M = r)).card : ℤ) =
    max (⌈b⌉ - ⌈a⌉) 0 at hc
  rw [max_eq_left hceil] at hc
  have hcq : (((Ico t (t + N)).filter (fun i => i % M = r)).card : ℚ) =
      (⌈b⌉ : ℚ) - (⌈a⌉ : ℚ) := by exact_mod_cast hc
  have ha₁ := Int.le_ceil a
  have ha₂ := Int.ceil_lt_add_one a
  have hb₁ := Int.le_ceil b
  have hb₂ := Int.ceil_lt_add_one b
  have hdiff : b - a = (N : ℚ) / M := by
    dsimp [a, b]
    push_cast
    ring
  have hbound : |(((Ico t (t + N)).filter (fun i => i % M = r)).card : ℚ) -
      (N : ℚ) / M| ≤ 2 := by
    rw [hcq, abs_le]
    constructor <;> linarith
  have hreal := (Rat.cast_le (K := ℝ)).2 hbound
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_ofNat] using hreal

/-- The Chinese remainder theorem in residue form. -/
theorem crt_residue {s : ℕ} (M : Fin s → ℕ) (hM : ∀ k, 0 < M k)
    (hcop : Pairwise (fun k l => Nat.Coprime (M k) (M l))) (r : Fin s → ℕ)
    (hr : ∀ k, r k < M k) :
    ∃ R < ∏ k, M k, ∀ n : ℕ, (∀ k, n % M k = r k) ↔ n % (∏ k, M k) = R := by
  classical
  let L := (Finset.univ : Finset (Fin s)).toList
  have hL : L.Pairwise (fun k l => Nat.Coprime (M k) (M l)) := by
    apply (Finset.nodup_toList _).pairwise_of_forall_ne
    intro k hk l hl hkl
    exact hcop hkl
  let R := Nat.chineseRemainderOfList r M L hL
  have hRlt : (R : ℕ) < ∏ k, M k := by
    have h := Nat.chineseRemainderOfList_lt_prod r M L hL
      (fun k _ => Nat.ne_of_gt (hM k))
    simpa [R, L, Finset.prod_map_toList] using h
  have hR : ∀ k, (R : ℕ) % M k = r k := by
    intro k
    have h := R.property k (by simp [L])
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hr k)] using h
  refine ⟨R, hRlt, ?_⟩
  intro n
  have hp : Nat.ModEq (∏ k, M k) n (R : ℕ) ↔
      ∀ k, Nat.ModEq (M k) n (R : ℕ) := by
    simpa [L, Finset.prod_map_toList] using
      (Nat.modEq_list_map_prod_iff (a := n) (b := (R : ℕ)) hL)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hRlt, hR] using hp.symm

/-- Elementary boxes: the count is within `2` of `N` times the volume. -/
theorem card_elementary_box {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k)
    (hcop : Pairwise (fun k l => Nat.Coprime (b k) (b l))) (j c : Fin s → ℕ)
    (hc : ∀ k, c k < b k ^ j k) (t N : ℕ) :
    |(((Ico t (t + N)).filter
        (fun i => ∀ k, ⌊(b k : ℝ) ^ j k * radInv (b k) i⌋₊ = c k)).card : ℝ)
      - N * ∏ k, ((b k : ℝ) ^ j k)⁻¹| ≤ 2 := by
  classical
  choose r hr heq using fun k => floor_radInv_eq_iff (hb k) (j k) (c k) (hc k)
  have hpos : ∀ k, 0 < b k ^ j k := by
    intro k
    exact pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (hb k)) _
  have hpowcop : Pairwise (fun k l => Nat.Coprime (b k ^ j k) (b l ^ j l)) := by
    intro k l hkl
    exact (hcop hkl).pow _ _
  obtain ⟨R, hR, hcrt⟩ := crt_residue (fun k => b k ^ j k) hpos hpowcop r hr
  have hfilter :
      (Ico t (t + N)).filter
          (fun i => ∀ k, ⌊(b k : ℝ) ^ j k * radInv (b k) i⌋₊ = c k) =
        (Ico t (t + N)).filter (fun i => i % (∏ k, b k ^ j k) = R) := by
    apply Finset.filter_congr
    intro i hi
    exact (forall_congr' (fun k => heq k i)).trans (hcrt i)
  rw [hfilter]
  have hprod : 0 < ∏ k, b k ^ j k := Finset.prod_pos (fun k _ => hpos k)
  simpa only [Nat.cast_prod, Nat.cast_pow, div_eq_mul_inv, Finset.prod_inv_distrib]
    using card_mod_window hprod hR t N

/-- Expanding a product of signed sums of elementary indicators. -/
theorem prod_expand {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k)
    (hcop : Pairwise (fun k l => Nat.Coprime (b k) (b l))) {α : Type*} (F : Fin s → Finset α)
    (lev idx : α → ℕ) (wt : α → ℝ) (hwt : ∀ p, |wt p| ≤ 1)
    (hidx : ∀ k, ∀ p ∈ F k, idx p < b k ^ lev p) (t N : ℕ) :
    |(∑ i ∈ Ico t (t + N), ∏ k, ∑ p ∈ F k,
        wt p * (if ⌊(b k : ℝ) ^ lev p * radInv (b k) i⌋₊ = idx p then (1 : ℝ) else 0))
      - N * ∏ k, ∑ p ∈ F k, wt p * ((b k : ℝ) ^ lev p)⁻¹| ≤ 2 * ∏ k, ((F k).card : ℝ) := by
  classical
  let T := Fintype.piFinset F
  let W : (Fin s → α) → ℝ := fun x => ∏ k, wt (x k)
  let V : (Fin s → α) → ℝ := fun x => ∏ k, ((b k : ℝ) ^ lev (x k))⁻¹
  let C : (Fin s → α) → ℝ := fun x =>
    (((Ico t (t + N)).filter (fun i =>
      ∀ k, ⌊(b k : ℝ) ^ lev (x k) * radInv (b k) i⌋₊ = idx (x k))).card : ℝ)
  have hcount (x : Fin s → α) :
      (∑ i ∈ Ico t (t + N), ∏ k,
        if ⌊(b k : ℝ) ^ lev (x k) * radInv (b k) i⌋₊ = idx (x k)
        then (1 : ℝ) else 0) = C x := by
    simp only [Fintype.prod_boole, C, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : ∀ k, ⌊(b k : ℝ) ^ lev (x k) * radInv (b k) i⌋₊ = idx (x k)
    · simp [h]
    · simp [h]
  have hsum :
      (∑ i ∈ Ico t (t + N), ∏ k, ∑ p ∈ F k,
        wt p * (if ⌊(b k : ℝ) ^ lev p * radInv (b k) i⌋₊ = idx p
          then (1 : ℝ) else 0)) = ∑ x ∈ T, W x * C x := by
    simp_rw [Finset.prod_univ_sum, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.mul_sum, hcount]
  have hvol :
      (∏ k, ∑ p ∈ F k, wt p * ((b k : ℝ) ^ lev p)⁻¹) =
        ∑ x ∈ T, W x * V x := by
    simp_rw [Finset.prod_univ_sum, Finset.prod_mul_distrib]
    rfl
  have hW (x : Fin s → α) : |W x| ≤ 1 := by
    dsimp [W]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun k _ => abs_nonneg _) (fun k _ => hwt (x k))
  have hC (x : Fin s → α) (hx : x ∈ T) : |C x - N * V x| ≤ 2 := by
    apply card_elementary_box b hb hcop (fun k => lev (x k)) (fun k => idx (x k))
    intro k
    exact hidx k (x k) (Fintype.mem_piFinset.mp hx k)
  rw [hsum, hvol]
  calc
    |(∑ x ∈ T, W x * C x) - N * ∑ x ∈ T, W x * V x| =
        |∑ x ∈ T, W x * (C x - N * V x)| := by
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ ≤ ∑ x ∈ T, |W x * (C x - N * V x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ T, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [abs_mul]
      calc
        |W x| * |C x - N * V x| ≤ 1 * 2 :=
          mul_le_mul (hW x) (hC x hx) (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    _ = 2 * ∏ k, ((F k).card : ℝ) := by
      simp [T, Fintype.card_piFinset, Nat.cast_prod, mul_comm]

/-! ## One-dimensional `b`-adic decomposition -/

theorem ind_lt_step (b q d T : ℕ) (hb : 0 < b) (hd : d < b) :
    (if T < b * q + d then (1 : ℝ) else 0) =
      (if T / b < q then (1 : ℝ) else 0) + ∑ e ∈ range d, if T = b * q + e then (1 : ℝ) else 0 := by
  have hdiv : T / b < q ↔ T < b * q := by
    rw [Nat.div_lt_iff_lt_mul hb, mul_comm]
  simp only [hdiv]
  generalize b * q = M
  by_cases h1 : T < M
  · rw [if_pos h1, if_pos (by omega : T < M + d), Finset.sum_eq_zero]
    · norm_num
    · intro e _
      rw [if_neg (by omega)]
  · rw [if_neg h1, zero_add]
    by_cases h2 : T < M + d
    · rw [if_pos h2, Finset.sum_eq_single (T - M)]
      · rw [if_pos (by omega)]
      · intro e _ he
        rw [if_neg (by omega)]
      · intro hne
        exact absurd (Finset.mem_range.2 (by omega)) hne
    · rw [if_neg h2, Finset.sum_eq_zero]
      intro e he
      have := Finset.mem_range.1 he
      rw [if_neg (by omega)]

theorem floor_pow_succ_div {b : ℕ} (hb : 0 < b) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ⌊(b : ℝ) ^ (m + 1) * x⌋₊ / b = ⌊(b : ℝ) ^ m * x⌋₊ := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← Nat.floor_div_natCast]
  congr 1
  rw [div_eq_iff hb0]
  ring

/-- The digit expansion of `[0, β / b ^ m)` into disjoint `b`-adic intervals. -/
theorem digit_decomp {b : ℕ} (hb : 2 ≤ b) (m β : ℕ) (hβ : β ≤ b ^ m) :
    ∃ D : Finset (ℕ × ℕ), D.card ≤ (b - 1) * m + 1 ∧ (∀ p ∈ D, p.1 ≤ m ∧ p.2 < b ^ p.1) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 →
        (if ⌊(b : ℝ) ^ m * x⌋₊ < β then (1 : ℝ) else 0) =
          ∑ p ∈ D, if ⌊(b : ℝ) ^ p.1 * x⌋₊ = p.2 then (1 : ℝ) else 0) ∧
      (β : ℝ) / (b : ℝ) ^ m = ∑ p ∈ D, ((b : ℝ) ^ p.1)⁻¹ := by
  classical
  have hb0 : 0 < b := by omega
  induction m generalizing β with
  | zero =>
      have hβ1 : β ≤ 1 := by simpa using hβ
      by_cases hz : β = 0
      · subst β
        refine ⟨∅, ?_, ?_, ?_, ?_⟩ <;> simp
      · have he : β = 1 := by omega
        subst β
        refine ⟨{(0, 0)}, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · intro x hx hx1
          have hf : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
          rw [Finset.sum_singleton]
          simp [hf]
        · simp
  | succ m ih =>
      let q := β / b
      let d := β % b
      have hd : d < b := Nat.mod_lt β hb0
      have hβeq : β = b * q + d := (Nat.div_add_mod β b).symm
      have hq : q ≤ b ^ m := by
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul hb0).2
        rw [pow_succ] at hβ
        nlinarith
      obtain ⟨D, hcard, hidx, hind, hvol⟩ := ih q hq
      let E : Finset (ℕ × ℕ) := (range d).image (fun e => (m + 1, b * q + e))
      have hinj : Function.Injective (fun e : ℕ => (m + 1, b * q + e)) := by
        intro a c h
        have hs := congrArg Prod.snd h
        dsimp at hs
        omega
      have hdis : Disjoint D E := by
        apply Finset.disjoint_left.mpr
        intro p hp hpE
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpE
        have hlev := (hidx _ hp).1
        dsimp at hlev
        omega
      refine ⟨D ∪ E, ?_, ?_, ?_, ?_⟩
      · have hE : E.card ≤ d := by
          exact (Finset.card_image_le).trans_eq (Finset.card_range d)
        have hc := Finset.card_union_le D E
        rw [Nat.mul_succ]
        omega
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · obtain ⟨hlev, hbound⟩ := hidx p hp
          exact ⟨by omega, hbound⟩
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
          have hed : e < d := Finset.mem_range.mp he
          constructor
          · exact le_rfl
          · dsimp
            omega
      · intro x hx hx1
        rw [Finset.sum_union hdis]
        simp only [E, Finset.sum_image (fun a ha c hc h => hinj h)]
        have hs := ind_lt_step b q d ⌊(b : ℝ) ^ (m + 1) * x⌋₊ hb0 hd
        rw [← hβeq, floor_pow_succ_div hb0 m hx, hind x hx hx1] at hs
        exact hs
      · rw [Finset.sum_union hdis]
        simp only [E, Finset.sum_image (fun a ha c hc h => hinj h),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← hvol]
        have hr : (β : ℝ) = (b : ℝ) * (q : ℝ) + (d : ℝ) := by
          exact_mod_cast hβeq
        have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb0)
        rw [hr, pow_succ]
        field_simp
        <;> ring

/-- Truncating `[0, u)` at level `m` changes the indicator only on one interval of level `m`. -/
theorem ind_lt_approx {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    |(if x < u then (1 : ℝ) else 0) -
        (if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * u⌋₊ then 1 else 0)| ≤
      if ⌊(b : ℝ) ^ m * x⌋₊ = ⌊(b : ℝ) ^ m * u⌋₊ then 1 else 0 := by
  have hmono : Monotone (fun y : ℝ => ⌊(b : ℝ) ^ m * y⌋₊) := by
    intro y z hyz
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyz (by positivity))
  by_cases he : ⌊(b : ℝ) ^ m * x⌋₊ = ⌊(b : ℝ) ^ m * u⌋₊
  · by_cases hxu : x < u <;> simp [he, hxu]
  · by_cases hxu : x < u
    · have hf : ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * u⌋₊ :=
        lt_of_le_of_ne (hmono hxu.le) he
      simp [he, hxu, hf]
    · have hf : ¬ ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * u⌋₊ :=
        not_lt_of_ge (hmono (le_of_not_gt hxu))
      simp [he, hxu, hf]

theorem floor_div_approx {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - (⌊(b : ℝ) ^ m * u⌋₊ : ℝ) / (b : ℝ) ^ m ∧
      u - (⌊(b : ℝ) ^ m * u⌋₊ : ℝ) / (b : ℝ) ^ m < ((b : ℝ) ^ m)⁻¹ := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hB : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb0 m
  have h1 := Nat.floor_le (mul_nonneg hB.le hu)
  have h2 := Nat.lt_floor_add_one ((b : ℝ) ^ m * u)
  have e : u - (⌊(b : ℝ) ^ m * u⌋₊ : ℝ) / (b : ℝ) ^ m =
      ((b : ℝ) ^ m * u - ⌊(b : ℝ) ^ m * u⌋₊) / (b : ℝ) ^ m := by
    rw [sub_div, mul_div_cancel_left₀ u hB.ne']
  rw [e]
  constructor
  · exact div_nonneg (by linarith) hB.le
  · rw [div_lt_iff₀ hB, inv_mul_cancel₀ hB.ne']
    linarith

theorem floor_le_pow {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {u : ℝ} (hu1 : u ≤ 1) :
    ⌊(b : ℝ) ^ m * u⌋₊ ≤ b ^ m := by
  have hB : (0 : ℝ) ≤ (b : ℝ) ^ m := by positivity
  have h : (b : ℝ) ^ m * u ≤ ((b ^ m : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_right hB hu1
  calc ⌊(b : ℝ) ^ m * u⌋₊ ≤ ⌊((b ^ m : ℕ) : ℝ)⌋₊ := Nat.floor_mono h
    _ = b ^ m := Nat.floor_natCast _

/-- Points of a window whose coordinate lies in one interval of level `m`. -/
theorem card_slab {b : ℕ} (hb : 2 ≤ b) (m c t N : ℕ) :
    (((Ico t (t + N)).filter (fun i => ⌊(b : ℝ) ^ m * radInv b i⌋₊ = c)).card : ℝ) ≤
      (N : ℝ) / (b : ℝ) ^ m + 2 := by
  have hbpos : 0 < b := by omega
  have hpow : 0 < (b : ℝ) ^ m := pow_pos (by exact_mod_cast hbpos) _
  by_cases hc : c < b ^ m
  · obtain ⟨r, hr, hres⟩ := floor_radInv_eq_iff hb m c hc
    have hfilter :
        (Ico t (t + N)).filter (fun i => ⌊(b : ℝ) ^ m * radInv b i⌋₊ = c) =
          (Ico t (t + N)).filter (fun i => i % b ^ m = r) := by
      apply Finset.filter_congr
      intro i hi
      exact hres i
    rw [hfilter]
    have hcount := (abs_le.mp (card_mod_window (pow_pos hbpos m) hr t N)).2
    simp only [Nat.cast_pow] at hcount
    linarith
  · have hempty :
        (Ico t (t + N)).filter (fun i => ⌊(b : ℝ) ^ m * radInv b i⌋₊ = c) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi heq
      have hlt : ⌊(b : ℝ) ^ m * radInv b i⌋₊ < b ^ m := by
        apply (Nat.floor_lt (mul_nonneg (le_of_lt hpow) (radInv_nonneg hb i))).mpr
        simpa only [Nat.cast_pow, mul_one] using
          (mul_lt_mul_of_pos_left (radInv_lt_one hb i) hpow)
      exact hc (heq ▸ hlt)
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 1) (hg : ∀ i ∈ S, |g i| ≤ 1) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, |f i - g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a S)
    have hga := hg a (Finset.mem_insert_self a S)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hP : |∏ i ∈ S, f i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun i _ => abs_nonneg _)
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc |f a * ∏ i ∈ S, f i - g a * ∏ i ∈ S, g i|
        = |(f a - g a) * ∏ i ∈ S, f i + g a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i)| := by
          congr 1
          ring
      _ ≤ |f a - g a| * |∏ i ∈ S, f i| + |g a| * |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ |f a - g a| * 1 + 1 * ∑ i ∈ S, |f i - g i| := by
          gcongr
      _ = |f a - g a| + ∑ i ∈ S, |f i - g i| := by ring

theorem log_bound {b N : ℕ} (hb : 2 ≤ b) (hN : 2 ≤ N) :
    ((Nat.log b N + 1 : ℕ) : ℝ) ≤ 2 / Real.log 2 * Real.log N := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.log 2 ≤ Real.log b :=
    Real.log_le_log (by norm_num) hbR
  have hlogN : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) hNR
  have hpow : (b : ℝ) ^ Nat.log b N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self b (by omega : N ≠ 0)
  have hpowlog := Real.log_le_log (pow_pos (by linarith : (0 : ℝ) < b) _) hpow
  rw [Real.log_pow] at hpowlog
  have hmul : (Nat.log b N : ℝ) * Real.log 2 ≤ Real.log N :=
    (mul_le_mul_of_nonneg_left hlogb (Nat.cast_nonneg _)).trans hpowlog
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ htwo).2
  push_cast
  nlinarith

/-! ## Signed decomposition of `[α, β)` -/

/-- Level of an index (both summands carry a pair `(level, index)`). -/
def slev : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ := Sum.elim Prod.fst Prod.fst

/-- Index of an interval. -/
def sidx : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ := Sum.elim Prod.snd Prod.snd

/-- Sign: `+1` on the left summand, `-1` on the right one. -/
noncomputable def swt : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem coord_decomp {b : ℕ} (hb : 2 ≤ b) (m α β : ℕ) (hα : α ≤ b ^ m) (hβ : β ≤ b ^ m) :
    ∃ F : Finset ((ℕ × ℕ) ⊕ (ℕ × ℕ)), (F.card : ℝ) ≤ 2 * (((b - 1) * m + 1 : ℕ) : ℝ) ∧
      (∀ p ∈ F, sidx p < b ^ slev p) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 →
        (if ⌊(b : ℝ) ^ m * x⌋₊ < β then (1 : ℝ) else 0) -
            (if ⌊(b : ℝ) ^ m * x⌋₊ < α then (1 : ℝ) else 0) =
          ∑ p ∈ F, swt p * (if ⌊(b : ℝ) ^ slev p * x⌋₊ = sidx p then (1 : ℝ) else 0)) ∧
      ((β : ℝ) - α) / (b : ℝ) ^ m = ∑ p ∈ F, swt p * ((b : ℝ) ^ slev p)⁻¹ := by
  classical
  obtain ⟨Dβ, hcβ, hpβ, hiβ, hvβ⟩ := digit_decomp hb m β hβ
  obtain ⟨Dα, hcα, hpα, hiα, hvα⟩ := digit_decomp hb m α hα
  refine ⟨Dβ.disjSum Dα, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_disjSum, Nat.cast_add]
    have hcβ' : (Dβ.card : ℝ) ≤ (((b - 1) * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcβ
    have hcα' : (Dα.card : ℝ) ≤ (((b - 1) * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcα
    linarith
  · intro p hp
    cases p with
    | inl p =>
      simpa [sidx, slev] using (hpβ p (Finset.inl_mem_disjSum.mp hp)).2
    | inr p =>
      simpa [sidx, slev] using (hpα p (Finset.inr_mem_disjSum.mp hp)).2
  · intro x hx hx1
    rw [hiβ x hx hx1, hiα x hx hx1, Finset.sum_disjSum]
    simp only [swt, slev, sidx, Sum.elim_inl, Sum.elim_inr, one_mul,
      neg_one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    rfl
  · rw [sub_div, hvβ, hvα, Finset.sum_disjSum]
    simp [swt, slev, Finset.sum_neg_distrib, sub_eq_add_neg]

/-! ## Boxes -/

theorem card_filter_eq_sum_prod {s : ℕ} (S : Finset ℕ) (P : Fin s → ℕ → Prop)
    [∀ k, DecidablePred (P k)] :
    (((S.filter (fun i => ∀ k, P k i)).card : ℕ) : ℝ) =
      ∑ i ∈ S, ∏ k, if P k i then (1 : ℝ) else 0 := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.prod_boole]
  simp

/-- One coordinate of a box `[lo, hi)` against its truncation `[⌊b^m lo⌋, ⌊b^m hi⌋)` at level `m`. -/
theorem coord_error {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {lo hi x : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hx : 0 ≤ x) :
    |(if lo ≤ x ∧ x < hi then (1 : ℝ) else 0) -
        ((if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * hi⌋₊ then (1 : ℝ) else 0) -
          (if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * lo⌋₊ then (1 : ℝ) else 0))| ≤
      (if ⌊(b : ℝ) ^ m * x⌋₊ = ⌊(b : ℝ) ^ m * hi⌋₊ then (1 : ℝ) else 0) +
        (if ⌊(b : ℝ) ^ m * x⌋₊ = ⌊(b : ℝ) ^ m * lo⌋₊ then (1 : ℝ) else 0) ∧
    |(if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * hi⌋₊ then (1 : ℝ) else 0) -
        (if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * lo⌋₊ then (1 : ℝ) else 0)| ≤ 1 := by
  have hind : (if lo ≤ x ∧ x < hi then (1 : ℝ) else 0) =
      (if x < hi then (1 : ℝ) else 0) - (if x < lo then (1 : ℝ) else 0) := by
    by_cases hxl : x < lo
    · have hnl : ¬ lo ≤ x := not_le.mpr hxl
      have hxh : x < hi := lt_of_lt_of_le hxl hlh
      simp [hxl, hnl, hxh]
    · have hlx : lo ≤ x := le_of_not_gt hxl
      simp [hxl, hlx]
  have hhi := ind_lt_approx hb m (hlo.trans hlh) hx
  have hlow := ind_lt_approx hb m hlo hx
  constructor
  · rw [hind]
    obtain ⟨hhi₁, hhi₂⟩ := abs_le.mp hhi
    obtain ⟨hlo₁, hlo₂⟩ := abs_le.mp hlow
    apply abs_le.mpr
    constructor <;> linarith
  · split_ifs <;> norm_num

/-- The box error at levels `m k` with `N ≤ b k ^ m k`. -/
theorem box_error {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k)
    (hcop : Pairwise (fun k l => Nat.Coprime (b k) (b l))) (m : Fin s → ℕ) (t N : ℕ)
    (hN : ∀ k, N ≤ b k ^ m k) (lo hi : Fin s → ℝ)
    (hbox : ∀ k, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ 1) :
    |(((Ico t (t + N)).filter
        (fun i => ∀ k, lo k ≤ radInv (b k) i ∧ radInv (b k) i < hi k)).card : ℝ)
      - N * ∏ k, (hi k - lo k)| ≤ 2 * (∏ k, (2 * (((b k - 1) * m k + 1 : ℕ) : ℝ))) + 8 * s := by
  classical
  let A : Fin s → ℕ := fun k => ⌊(b k : ℝ) ^ m k * lo k⌋₊
  let B : Fin s → ℕ := fun k => ⌊(b k : ℝ) ^ m k * hi k⌋₊
  let T : Fin s → ℕ → ℕ := fun k i => ⌊(b k : ℝ) ^ m k * radInv (b k) i⌋₊
  let f : Fin s → ℕ → ℝ := fun k i =>
    if lo k ≤ radInv (b k) i ∧ radInv (b k) i < hi k then 1 else 0
  let g : Fin s → ℕ → ℝ := fun k i =>
    (if T k i < B k then 1 else 0) - (if T k i < A k then 1 else 0)
  let h : Fin s → ℕ → ℝ := fun k i =>
    (if T k i = B k then 1 else 0) + (if T k i = A k then 1 else 0)
  let v : Fin s → ℝ := fun k => hi k - lo k
  let w : Fin s → ℝ := fun k => ((B k : ℝ) - A k) / (b k : ℝ) ^ m k
  have hp (k : Fin s) : 0 < (b k : ℝ) ^ m k := by
    have : 0 < (b k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (hb k))
    positivity
  have hn (k : Fin s) : (N : ℝ) ≤ (b k : ℝ) ^ m k := by
    exact_mod_cast hN k
  have hd (k : Fin s) : (N : ℝ) / (b k : ℝ) ^ m k ≤ 1 :=
    (div_le_one (hp k)).2 (hn k)
  have hA (k : Fin s) : A k ≤ b k ^ m k :=
    floor_le_pow (hb k) (m k) (le_trans (hbox k).2.1 (hbox k).2.2)
  have hB (k : Fin s) : B k ≤ b k ^ m k :=
    floor_le_pow (hb k) (m k) (hbox k).2.2
  have hAB (k : Fin s) : A k ≤ B k :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (hbox k).2.1 (le_of_lt (hp k)))
  have hfg (k : Fin s) (i : ℕ) : |f k i - g k i| ≤ h k i ∧ |g k i| ≤ 1 :=
    coord_error (hb k) (m k) (hbox k).1 (hbox k).2.1 (radInv_nonneg (hb k) i)
  have hf (k : Fin s) (i : ℕ) : |f k i| ≤ 1 := by
    dsimp [f]
    split_ifs <;> norm_num
  have hs (k : Fin s) : ∑ i ∈ Ico t (t + N), h k i ≤ 6 := by
    have h1 := card_slab (hb k) (m k) (B k) t N
    have h2 := card_slab (hb k) (m k) (A k) t N
    have heq : (∑ i ∈ Ico t (t + N), h k i) =
        (((Ico t (t + N)).filter (fun i => T k i = B k)).card : ℝ) +
        (((Ico t (t + N)).filter (fun i => T k i = A k)).card : ℝ) := by
      simp [h, Finset.sum_add_distrib]
    rw [heq]
    change (((Ico t (t + N)).filter (fun i => T k i = B k)).card : ℝ) ≤ _ at h1
    change (((Ico t (t + N)).filter (fun i => T k i = A k)).card : ℝ) ≤ _ at h2
    linarith [hd k]
  have hcount : |(∑ i ∈ Ico t (t + N), ∏ k, f k i) -
      ∑ i ∈ Ico t (t + N), ∏ k, g k i| ≤ 6 * (s : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Ico t (t + N), |(∏ k, f k i) - ∏ k, g k i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico t (t + N), ∑ k, h k i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (abs_prod_sub_prod_le univ (fun k => f k i) (fun k => g k i)
          (fun k _ => hf k i) (fun k _ => (hfg k i).2)).trans
          (Finset.sum_le_sum (fun k _ => (hfg k i).1))
      _ = ∑ k, ∑ i ∈ Ico t (t + N), h k i := Finset.sum_comm
      _ ≤ ∑ _k : Fin s, (6 : ℝ) := Finset.sum_le_sum (fun k _ => hs k)
      _ = 6 * (s : ℝ) := by simp; ring
  have hex (k : Fin s) := coord_decomp (hb k) (m k) (A k) (B k) (hA k) (hB k)
  choose F hFc hFi hFg hFw using hex
  have hweight : ∀ p, |swt p| ≤ 1 := by
    intro p
    cases p <;> simp [swt]
  have hgexp (k : Fin s) (i : ℕ) : g k i =
      ∑ p ∈ F k, swt p *
        (if ⌊(b k : ℝ) ^ slev p * radInv (b k) i⌋₊ = sidx p then (1 : ℝ) else 0) :=
    hFg k (radInv (b k) i) (radInv_nonneg (hb k) i) (radInv_lt_one (hb k) i)
  have hwexp (k : Fin s) : w k = ∑ p ∈ F k, swt p * ((b k : ℝ) ^ slev p)⁻¹ := hFw k
  have hexp : |(∑ i ∈ Ico t (t + N), ∏ k, g k i) - N * ∏ k, w k| ≤
      2 * (∏ k, (2 * (((b k - 1) * m k + 1 : ℕ) : ℝ))) := by
    calc
      _ = |(∑ i ∈ Ico t (t + N), ∏ k, ∑ p ∈ F k, swt p *
          (if ⌊(b k : ℝ) ^ slev p * radInv (b k) i⌋₊ = sidx p then (1 : ℝ) else 0)) -
          N * ∏ k, ∑ p ∈ F k, swt p * ((b k : ℝ) ^ slev p)⁻¹| := by
        simp_rw [hgexp, hwexp]
      _ ≤ 2 * ∏ k, ((F k).card : ℝ) := prod_expand b hb hcop F slev sidx swt hweight hFi t N
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun k _ => Nat.cast_nonneg _) (fun k _ => hFc k)) (by norm_num)
  have hv (k : Fin s) : |v k| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hbox k).2.1)]
    linarith [(hbox k).1, (hbox k).2.2]
  have hw (k : Fin s) : |w k| ≤ 1 := by
    have hab : (A k : ℝ) ≤ B k := by exact_mod_cast hAB k
    have hbb : (B k : ℝ) ≤ (b k : ℝ) ^ m k := by exact_mod_cast hB k
    have hw0 : 0 ≤ w k := div_nonneg (sub_nonneg.mpr hab) (le_of_lt (hp k))
    rw [abs_of_nonneg hw0]
    apply (div_le_one (hp k)).2
    linarith [Nat.cast_nonneg (A k) (α := ℝ)]
  have hvw (k : Fin s) : |v k - w k| ≤ 2 / (b k : ℝ) ^ m k := by
    have hlo := floor_div_approx (hb k) (m k) (hbox k).1
    have hhi := floor_div_approx (hb k) (m k) (le_trans (hbox k).1 (hbox k).2.1)
    change 0 ≤ lo k - (A k : ℝ) / (b k : ℝ) ^ m k ∧
      lo k - (A k : ℝ) / (b k : ℝ) ^ m k < ((b k : ℝ) ^ m k)⁻¹ at hlo
    change 0 ≤ hi k - (B k : ℝ) / (b k : ℝ) ^ m k ∧
      hi k - (B k : ℝ) / (b k : ℝ) ^ m k < ((b k : ℝ) ^ m k)⁻¹ at hhi
    dsimp [v, w]
    rw [sub_div]
    apply abs_le.mpr
    simp only [div_eq_mul_inv] at hlo hhi ⊢
    constructor <;> linarith [inv_pos.mpr (hp k)]
  have hvol : |(N : ℝ) * (∏ k, v k) - N * ∏ k, w k| ≤ 2 * (s : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    calc
      _ ≤ (N : ℝ) * ∑ k, |v k - w k| :=
        mul_le_mul_of_nonneg_left
          (abs_prod_sub_prod_le univ v w (fun k _ => hv k) (fun k _ => hw k))
          (Nat.cast_nonneg N)
      _ = ∑ k, (N : ℝ) * |v k - w k| := Finset.mul_sum ..
      _ ≤ ∑ _k : Fin s, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        calc
          (N : ℝ) * |v k - w k| ≤ N * (2 / (b k : ℝ) ^ m k) :=
            mul_le_mul_of_nonneg_left (hvw k) (Nat.cast_nonneg N)
          _ = 2 * ((N : ℝ) / (b k : ℝ) ^ m k) := by ring
          _ ≤ 2 := by linarith [hd k]
      _ = 2 * (s : ℝ) := by simp; ring
  rw [card_filter_eq_sum_prod]
  change |(∑ i ∈ Ico t (t + N), ∏ k, f k i) - N * ∏ k, v k| ≤ _
  have htri := abs_add_three
    ((∑ i ∈ Ico t (t + N), ∏ k, f k i) - ∑ i ∈ Ico t (t + N), ∏ k, g k i)
    ((∑ i ∈ Ico t (t + N), ∏ k, g k i) - N * ∏ k, w k)
    ((N : ℝ) * (∏ k, w k) - N * ∏ k, v k)
  rw [abs_sub_comm ((N : ℝ) * ∏ k, w k)] at htri
  have heq : ((∑ i ∈ Ico t (t + N), ∏ k, f k i) - ∑ i ∈ Ico t (t + N), ∏ k, g k i) +
      ((∑ i ∈ Ico t (t + N), ∏ k, g k i) - N * ∏ k, w k) +
      ((N : ℝ) * (∏ k, w k) - N * ∏ k, v k) =
      (∑ i ∈ Ico t (t + N), ∏ k, f k i) - N * ∏ k, v k := by ring
  rw [heq] at htri
  linarith

/-- The constant of the final bound. -/
noncomputable def constC {s : ℕ} (b : Fin s → ℕ) : ℝ :=
  2 * (∏ k, (4 * (b k : ℝ) / Real.log 2)) + 8 * s / Real.log 2 ^ s

theorem final_estimate {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k) {N : ℕ} (hN : 2 ≤ N) :
    2 * (∏ k, (2 * (((b k - 1) * (Nat.log (b k) N + 1) + 1 : ℕ) : ℝ))) + 8 * s ≤
      constC b * Real.log N ^ s := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hfactor (k : Fin s) :
      2 * (((b k - 1) * (Nat.log (b k) N + 1) + 1 : ℕ) : ℝ) ≤
        (4 * (b k : ℝ) / Real.log 2) * Real.log N := by
    have hbase : b k - 1 + 1 = b k := Nat.sub_add_cancel (by have := hb k; omega)
    have hnat : (b k - 1) * (Nat.log (b k) N + 1) + 1 ≤
        b k * (Nat.log (b k) N + 1) := by
      nlinarith
    have hcast : (((b k - 1) * (Nat.log (b k) N + 1) + 1 : ℕ) : ℝ) ≤
        (b k : ℝ) * ((Nat.log (b k) N + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc
      _ ≤ 2 * ((b k : ℝ) * ((Nat.log (b k) N + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcast (by norm_num)
      _ ≤ 2 * ((b k : ℝ) * (2 / Real.log 2 * Real.log N)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (log_bound (hb k) hN) (Nat.cast_nonneg _))
          (by norm_num)
      _ = _ := by ring
  have hprod :
      (∏ k, (2 * (((b k - 1) * (Nat.log (b k) N + 1) + 1 : ℕ) : ℝ))) ≤
        (∏ k, (4 * (b k : ℝ) / Real.log 2)) * Real.log N ^ s := by
    calc
      _ ≤ ∏ k, ((4 * (b k : ℝ) / Real.log 2) * Real.log N) :=
        Finset.prod_le_prod (by intros; positivity) (by intro k hk; exact hfactor k)
      _ = _ := by simp [Finset.prod_mul_distrib]
  have hp : Real.log 2 ^ s ≤ Real.log N ^ s :=
    pow_le_pow_left₀ (le_of_lt hlog) hlogN s
  have hc : 8 * (s : ℝ) ≤ (8 * s / Real.log 2 ^ s) * Real.log N ^ s := by
    calc
      _ = (8 * s / Real.log 2 ^ s) * Real.log 2 ^ s := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  calc
    _ ≤ 2 * ((∏ k, (4 * (b k : ℝ) / Real.log 2)) * Real.log N ^ s) +
        (8 * s / Real.log 2 ^ s) * Real.log N ^ s :=
      add_le_add (mul_le_mul_of_nonneg_left hprod (by norm_num)) hc
    _ = _ := by unfold constC; ring

/-- **Halton's bound** (extreme discrepancy, any window of `N ≥ 2` consecutive indices). -/
theorem halton_discrepancy {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k)
    (hcop : Pairwise (fun k l => Nat.Coprime (b k) (b l))) (t N : ℕ) (hN : 2 ≤ N)
    (lo hi : Fin s → ℝ) (hbox : ∀ k, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ 1) :
    |(((Ico t (t + N)).filter
        (fun i => ∀ k, lo k ≤ radInv (b k) i ∧ radInv (b k) i < hi k)).card : ℝ) / N
      - ∏ k, (hi k - lo k)| ≤ constC b * Real.log N ^ s / N := by
  have hm : ∀ k, N ≤ b k ^ (Nat.log (b k) N + 1) := by
    intro k
    exact (Nat.lt_pow_succ_log_self (by have := hb k; omega) N).le
  have h := (box_error b hb hcop (fun k => Nat.log (b k) N + 1)
    t N hm lo hi hbox).trans (final_estimate b hb hN)
  let a : ℝ := (((Ico t (t + N)).filter
    (fun i => ∀ k, lo k ≤ radInv (b k) i ∧ radInv (b k) i < hi k)).card : ℝ)
  let v : ℝ := ∏ k, (hi k - lo k)
  change |a - (N : ℝ) * v| ≤ constC b * Real.log N ^ s at h
  change |a / (N : ℝ) - v| ≤ constC b * Real.log N ^ s / N
  have hNp : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  calc
    |a / (N : ℝ) - v| = |(a - (N : ℝ) * v) / N| := by
      congr 1
      field_simp
    _ = |a - (N : ℝ) * v| / N := by rw [abs_div, abs_of_pos hNp]
    _ ≤ constC b * Real.log N ^ s / N :=
      div_le_div_of_nonneg_right h hNp.le

/-! ## Examples -/

/-- `φ₂(1) = 1/2`. -/
example : radInv 2 1 = 1 / 2 := by
  rw [radInv_rec (le_refl 2)]
  norm_num [radInv_zero]

/-- `5 = 12` in base 3, so `φ₃(5) = 2/3 + 1/9 = 7/9`. -/
example : radInv 3 5 = 7 / 9 := by
  rw [radInv_rec (by norm_num : 2 ≤ 3), radInv_rec (by norm_num : 2 ≤ 3) (5 / 3)]
  norm_num [radInv_zero]

/-- The bases `2, 3` are pairwise coprime. -/
theorem pairwise_coprime_two_three :
    Pairwise (fun k l : Fin 2 => Nat.Coprime (![2, 3] k) (![2, 3] l)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- In any window of `N` consecutive indices, the 2-D Halton points in bases `2, 3` in the elementary box
`[0, 1/2) × [0, 1/3)` number `N/6` up to an error of at most `2`. -/
example (t N : ℕ) :
    |(((Ico t (t + N)).filter (fun i => ∀ k : Fin 2,
        ⌊((![2, 3] k : ℕ) : ℝ) ^ (![1, 1] k) * radInv (![2, 3] k) i⌋₊ = ![0, 0] k)).card : ℝ)
      - N * ∏ k : Fin 2, (((![2, 3] k : ℕ) : ℝ) ^ (![1, 1] k))⁻¹| ≤ 2 :=
  card_elementary_box ![2, 3] (by decide) pairwise_coprime_two_three ![1, 1] ![0, 0] (by decide) t N

/-- Halton's bound for the first `N` points of the 2-D Halton sequence in bases `2, 3`. -/
example (N : ℕ) (hN : 2 ≤ N) (lo hi : Fin 2 → ℝ)
    (hbox : ∀ k, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ 1) :
    |(((Ico 0 (0 + N)).filter
        (fun i => ∀ k, lo k ≤ radInv (![2, 3] k) i ∧ radInv (![2, 3] k) i < hi k)).card : ℝ) / N
      - ∏ k, (hi k - lo k)| ≤ constC ![2, 3] * Real.log N ^ 2 / N :=
  halton_discrepancy ![2, 3] (by decide) pairwise_coprime_two_three 0 N hN lo hi hbox

end Halton


/-!
# mo-332167, part A: the Schmidt lower bound by Halász's Riesz-product argument, on a dyadic grid

Points `p : Fin N → ℝ × ℝ` (anywhere). Choose `n` with `2N ≤ 2^n ≤ 4N`. Cells `i, j < 2^(n+1)` with
midpoints `u n i = (2i+1)/2^(n+2)`. `D p n i j` = #points in `[0, u i] × [0, u j]` minus `N · u i · u j`.
Level `k ≤ n` rectangles have size `2^-k × 2^-(n-k)`; cell `(i, j)` lies in the level-`k` rectangle with
indices `(i / 2^(n+1-k), j / 2^(k+1))`. The test function `f k` is `-(Haar sign)` on unoccupied level-`k`
rectangles and `0` on occupied ones; `F S = ∏_{k ∈ S} f k`; `Phi = ∏_k (1 + f k / 4)`.
Conclusion `exists_big_D`: some cell has `|D| ≥ (n+1)/3072`.
-/

open Finset

namespace Sol332167

/-! ## Definitions -/

/-- Midpoint of cell `i` at resolution `2^(n+1)`: `(2i+1)/2^(n+2)`. -/
noncomputable def u (n i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / 2 ^ (n + 2)

/-- Haar sign read off bit `c` of `i`: `+1` on the left half of each block of `2^(c+1)` cells,
`-1` on the right half. -/
noncomputable def hs (c i : ℕ) : ℝ := if (i / 2 ^ c) % 2 = 0 then 1 else -1

/-- The level-`k` dyadic rectangle with indices `(a, b)`, of size `2^-k × 2^-(n-k)`, contains a point. -/
def occ {N : ℕ} (p : Fin N → ℝ × ℝ) (n k a b : ℕ) : Prop :=
  ∃ t, (a : ℝ) / 2 ^ k ≤ (p t).1 ∧ (p t).1 < ((a : ℝ) + 1) / 2 ^ k ∧
    (b : ℝ) / 2 ^ (n - k) ≤ (p t).2 ∧ (p t).2 < ((b : ℝ) + 1) / 2 ^ (n - k)

open Classical in
/-- The level-`k` test function at cell `(i, j)`. -/
noncomputable def f {N : ℕ} (p : Fin N → ℝ × ℝ) (n k i j : ℕ) : ℝ :=
  if occ p n k (i / 2 ^ (n + 1 - k)) (j / 2 ^ (k + 1)) then 0 else -(hs (n - k) i * hs k j)

open Classical in
/-- Counting discrepancy of the anchored closed box `[0, u i] × [0, u j]` (points with nonnegative
coordinates are the relevant case). -/
noncomputable def D {N : ℕ} (p : Fin N → ℝ × ℝ) (n i j : ℕ) : ℝ :=
  ((univ.filter (fun t => (p t).1 ≤ u n i ∧ (p t).2 ≤ u n j)).card : ℝ) - N * (u n i * u n j)

/-- Product of the test functions over the levels in `S`. -/
noncomputable def F {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (i j : ℕ) : ℝ :=
  ∏ k ∈ S, f p n k i j

/-- The Riesz product `∏_{k ≤ n} (1 + f k / 4)`. -/
noncomputable def Phi {N : ℕ} (p : Fin N → ℝ × ℝ) (n i j : ℕ) : ℝ :=
  ∏ k ∈ range (n + 1), (1 + (1 / 4 : ℝ) * f p n k i j)

/-- Sum over the `2^(n+1) × 2^(n+1)` grid. -/
noncomputable def gsum (n : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), g i j

/-- `2^-(max S - min S)` (and `1` for the empty set). -/
noncomputable def spreadW (S : Finset ℕ) : ℝ :=
  if h : S.Nonempty then (1 / 2 : ℝ) ^ (S.max' h - S.min' h) else 1

open Classical in
/-- Number of unoccupied level-`k` rectangles. -/
noncomputable def nEmpty {N : ℕ} (p : Fin N → ℝ × ℝ) (n k : ℕ) : ℕ :=
  ((range (2 ^ k) ×ˢ range (2 ^ (n - k))).filter (fun ab => ¬ occ p n k ab.1 ab.2)).card

/-! ## One-dimensional block sums -/

theorem sum_range_mul' (m L : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (m * L), g i = ∑ α ∈ range m, ∑ r ∈ range L, g (α * L + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

theorem hs_corner (c α : ℕ) : hs c (α * 2 ^ (c + 1)) = 1 := by
  unfold hs
  rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm,
    Nat.mul_div_cancel _ (by positivity)]
  simp

theorem hs_sq (c i : ℕ) : hs c i * hs c i = 1 := by
  unfold hs
  split_ifs <;> norm_num

theorem hs_sum_zero (c α : ℕ) : ∑ r ∈ range (2 ^ (c + 1)), hs c (α * 2 ^ (c + 1) + r) = 0 := by
  have hp : 0 < 2 ^ c := by positivity
  have hdiv (t r : ℕ) (hr : r < 2 ^ c) :
      (t * 2 ^ c + r) / 2 ^ c = t := by
    rw [Nat.mul_comm t (2 ^ c), Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hleft (r : ℕ) (hr : r < 2 ^ c) :
      hs c (α * 2 ^ (c + 1) + r) = 1 := by
    have he : α * 2 ^ (c + 1) + r = (α * 2) * 2 ^ c + r := by
      rw [pow_succ]
      ring
    simp [hs, he, hdiv _ _ hr]
  have hright (r : ℕ) (hr : r < 2 ^ c) :
      hs c (α * 2 ^ (c + 1) + (2 ^ c + r)) = -1 := by
    have he : α * 2 ^ (c + 1) + (2 ^ c + r) = (α * 2 + 1) * 2 ^ c + r := by
      rw [pow_succ]
      ring
    simp [hs, he, hdiv _ _ hr, Nat.add_mod]
  have hlen : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by
    rw [pow_succ]
    omega
  calc
    _ = ∑ r ∈ range (2 ^ c + 2 ^ c), hs c (α * 2 ^ (c + 1) + r) := by
      rw [← hlen]
    _ = (∑ r ∈ range (2 ^ c), (1 : ℝ)) + ∑ r ∈ range (2 ^ c), (-1 : ℝ) := by
      rw [Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro r hr
        exact hleft r (Finset.mem_range.mp hr)
      · apply Finset.sum_congr rfl
        intro r hr
        exact hright r (Finset.mem_range.mp hr)
    _ = 0 := by simp

theorem hs_sum_u (n c α : ℕ) :
    ∑ r ∈ range (2 ^ (c + 1)), u n (α * 2 ^ (c + 1) + r) * hs c (α * 2 ^ (c + 1) + r)
      = -((2 : ℝ) ^ (c + 1)) ^ 2 / 2 ^ (n + 3) := by
  have hp : 0 < 2 ^ c := by positivity
  have hl (r : ℕ) (hr : r < 2 ^ c) :
      hs c (α * 2 ^ (c + 1) + r) = 1 := by
    have he : α * 2 ^ (c + 1) + r = r + (α * 2) * 2 ^ c := by
      rw [pow_succ]
      ring
    rw [hs, he, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr]
    simp
  have hr (r : ℕ) (hr : r < 2 ^ c) :
      hs c (α * 2 ^ (c + 1) + (2 ^ c + r)) = -1 := by
    have he : α * 2 ^ (c + 1) + (2 ^ c + r) = r + (α * 2 + 1) * 2 ^ c := by
      rw [pow_succ]
      ring
    rw [hs, he, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr]
    simp
  have hlen : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by
    rw [pow_succ]
    omega
  rw [hlen, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have hpair (r : ℕ) (h : r ∈ range (2 ^ c)) :
      u n (α * (2 ^ c + 2 ^ c) + r) * hs c (α * (2 ^ c + 2 ^ c) + r) +
        u n (α * (2 ^ c + 2 ^ c) + (2 ^ c + r)) *
          hs c (α * (2 ^ c + 2 ^ c) + (2 ^ c + r)) =
      -(2 * (2 : ℝ) ^ c) / 2 ^ (n + 2) := by
    rw [← hlen, hl r (mem_range.mp h), hr r (mem_range.mp h)]
    simp only [u, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [Finset.sum_congr rfl hpair]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show n + 3 = (n + 2) + 1 by omega, pow_succ, pow_succ]
  ring

theorem hs_sum_ind (n c α : ℕ) (x : ℝ)
    (hx : ¬ ((α : ℝ) * 2 ^ (c + 1) / 2 ^ (n + 1) ≤ x ∧
      x < ((α : ℝ) + 1) * 2 ^ (c + 1) / 2 ^ (n + 1))) :
    ∑ r ∈ range (2 ^ (c + 1)), (if x ≤ u n (α * 2 ^ (c + 1) + r) then (1 : ℝ) else 0) *
      hs c (α * 2 ^ (c + 1) + r) = 0 := by
  classical
  have hd : 0 < (2 : ℝ) ^ (n + 1) := by positivity
  have hu (r : ℕ) :
      u n (α * 2 ^ (c + 1) + r) =
        ((α : ℝ) * 2 ^ (c + 1) + (r : ℝ) + 1 / 2) / 2 ^ (n + 1) := by
    simp only [u, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    ring
  by_cases hl : (α : ℝ) * 2 ^ (c + 1) / 2 ^ (n + 1) ≤ x
  · have hx' : ((α : ℝ) + 1) * 2 ^ (c + 1) / 2 ^ (n + 1) ≤ x :=
      le_of_not_gt (fun h => hx ⟨hl, h⟩)
    apply Finset.sum_eq_zero
    intro r hr
    have hr' : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (c + 1) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    have hb : u n (α * 2 ^ (c + 1) + r) <
        ((α : ℝ) + 1) * 2 ^ (c + 1) / 2 ^ (n + 1) := by
      rw [hu]
      apply (div_lt_div_iff_of_pos_right hd).2
      nlinarith
    simp [if_neg (not_le_of_gt (lt_of_lt_of_le hb hx'))]
  · have hx' : x < (α : ℝ) * 2 ^ (c + 1) / 2 ^ (n + 1) := lt_of_not_ge hl
    calc
      _ = ∑ r ∈ range (2 ^ (c + 1)), hs c (α * 2 ^ (c + 1) + r) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hb : (α : ℝ) * 2 ^ (c + 1) / 2 ^ (n + 1) <
            u n (α * 2 ^ (c + 1) + r) := by
          rw [hu]
          apply (div_lt_div_iff_of_pos_right hd).2
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          linarith
        simp [if_pos (le_of_lt (lt_trans hx' hb))]
      _ = 0 := hs_sum_zero c α

theorem hs_const (c c' α r : ℕ) (hcc : c < c') (hr : r < 2 ^ (c + 1)) :
    hs c' (α * 2 ^ (c + 1) + r) = hs c' (α * 2 ^ (c + 1)) := by
  have hp : (2 : ℕ) ^ c' = 2 ^ (c + 1) * 2 ^ (c' - (c + 1)) := by
    calc
      2 ^ c' = 2 ^ ((c + 1) + (c' - (c + 1))) := by
        congr 1
        omega
      _ = _ := pow_add _ _ _
  have hpos : 0 < (2 : ℕ) ^ (c + 1) := by positivity
  have hd : (α * 2 ^ (c + 1) + r) / 2 ^ (c + 1) = α := by
    rw [Nat.mul_comm α (2 ^ (c + 1)), Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hr, Nat.add_zero]
  unfold hs
  rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hd,
    Nat.mul_div_cancel _ hpos]

theorem div_block (c e α r : ℕ) (hce : c + 1 ≤ e) (hr : r < 2 ^ (c + 1)) :
    (α * 2 ^ (c + 1) + r) / 2 ^ e = α * 2 ^ (c + 1) / 2 ^ e := by
  have hp : 0 < (2 : ℕ) ^ (c + 1) := by positivity
  have he : (2 : ℕ) ^ e = 2 ^ (c + 1) * 2 ^ (e - (c + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  simp [Nat.add_comm, Nat.add_mul_div_right, Nat.div_eq_of_lt hr, hp]

/-! ## Blocks of the grid -/

theorem gsum_blocks (n cx cy : ℕ) (hx : cx ≤ n) (hy : cy ≤ n) (g : ℕ → ℕ → ℝ) :
    gsum n g = ∑ α ∈ range (2 ^ (n - cx)), ∑ β ∈ range (2 ^ (n - cy)),
      ∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
        g (α * 2 ^ (cx + 1) + r) (β * 2 ^ (cy + 1) + q) := by
  have hxpow : 2 ^ (n + 1) = 2 ^ (n - cx) * 2 ^ (cx + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hypow : 2 ^ (n + 1) = 2 ^ (n - cy) * 2 ^ (cy + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hj (i : ℕ) :
      (∑ j ∈ range (2 ^ (n + 1)), g i j) =
        ∑ β ∈ range (2 ^ (n - cy)), ∑ q ∈ range (2 ^ (cy + 1)),
          g i (β * 2 ^ (cy + 1) + q) := by
    rw [hypow, sum_range_mul']
  calc
    gsum n g = ∑ α ∈ range (2 ^ (n - cx)), ∑ r ∈ range (2 ^ (cx + 1)),
        ∑ j ∈ range (2 ^ (n + 1)), g (α * 2 ^ (cx + 1) + r) j := by
      unfold gsum
      simpa only [← hxpow] using
        (sum_range_mul' (2 ^ (n - cx)) (2 ^ (cx + 1))
          (fun i => ∑ j ∈ range (2 ^ (n + 1)), g i j))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro α hα
      simp_rw [hj]
      rw [Finset.sum_comm]

theorem f_abs_le {N : ℕ} (p : Fin N → ℝ × ℝ) (n k i j : ℕ) : |f p n k i j| ≤ 1 := by
  unfold f hs
  split_ifs <;> norm_num

theorem F_abs_le {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (i j : ℕ) :
    |F p n S i j| ≤ 1 := by
  unfold F
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun k _ => abs_nonneg (f p n k i j))
    (fun k _ => f_abs_le p n k i j)

/-- On a block of `2^(n - max S + 1) × 2^(min S + 1)` cells, `F S` is its value at the corner times the
two Haar signs of the block. -/
theorem F_block {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range (n + 1))
    (hne : S.Nonempty) (α β r q : ℕ)
    (hr : r < 2 ^ (n - S.max' hne + 1)) (hq : q < 2 ^ (S.min' hne + 1)) :
    F p n S (α * 2 ^ (n - S.max' hne + 1) + r) (β * 2 ^ (S.min' hne + 1) + q) =
      F p n S (α * 2 ^ (n - S.max' hne + 1)) (β * 2 ^ (S.min' hne + 1)) *
        (hs (n - S.max' hne) (α * 2 ^ (n - S.max' hne + 1) + r) *
          hs (S.min' hne) (β * 2 ^ (S.min' hne + 1) + q)) := by
  classical
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ S := Finset.min'_mem S hne
  have hb : b ∈ S := Finset.max'_mem S hne
  have hbn : b ≤ n := by
    have := Finset.mem_range.mp (hS hb)
    omega
  let i := α * 2 ^ (n - b + 1) + r
  let j := β * 2 ^ (a + 1) + q
  let i₀ := α * 2 ^ (n - b + 1)
  let j₀ := β * 2 ^ (a + 1)
  change F p n S i j = F p n S i₀ j₀ * (hs (n - b) i * hs a j)
  have hf : ∀ k ∈ S, f p n k i j = f p n k i₀ j₀ *
      (if k = b then hs (n - b) i else 1) * (if k = a then hs a j else 1) := by
    intro k hk
    have hak : a ≤ k := Finset.min'_le S k hk
    have hkb : k ≤ b := Finset.le_max' S k hk
    have hkn : k ≤ n := le_trans hkb hbn
    have hi : i / 2 ^ (n + 1 - k) = i₀ / 2 ^ (n + 1 - k) :=
      div_block (n - b) (n + 1 - k) α r (by omega) hr
    have hj : j / 2 ^ (k + 1) = j₀ / 2 ^ (k + 1) :=
      div_block a (k + 1) β q (by omega) hq
    have hx : hs (n - k) i = hs (n - k) i₀ *
        (if k = b then hs (n - b) i else 1) := by
      by_cases h : k = b
      · subst k
        have hc : hs (n - b) i₀ = 1 := hs_corner (n - b) α
        simp [hc]
      · have hc : hs (n - k) i = hs (n - k) i₀ :=
          hs_const (n - b) (n - k) α r (by omega) hr
        simp [h, hc]
    have hy : hs k j = hs k j₀ * (if k = a then hs a j else 1) := by
      by_cases h : k = a
      · subst k
        have hc : hs a j₀ = 1 := hs_corner a β
        simp [hc]
      · have hc : hs k j = hs k j₀ := hs_const a k β q (by omega) hq
        simp [h, hc]
    by_cases ho : occ p n k (i₀ / 2 ^ (n + 1 - k)) (j₀ / 2 ^ (k + 1))
    · simp [f, hi, hj, ho]
    · simp only [f, hi, hj, ho, if_false]
      rw [hx, hy]
      ring
  unfold F
  calc
    (∏ k ∈ S, f p n k i j) = ∏ k ∈ S, (f p n k i₀ j₀ *
        (if k = b then hs (n - b) i else 1) * (if k = a then hs a j else 1)) :=
      Finset.prod_congr rfl hf
    _ = (∏ k ∈ S, f p n k i₀ j₀) * (hs (n - b) i * hs a j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq', ha, hb, mul_assoc]

/-- If `F S` is nonzero at the corner of a block, the block's rectangle contains no point. -/
theorem F_corner_ne_zero {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range (n + 1))
    (hne : S.Nonempty) (α β : ℕ)
    (hF : F p n S (α * 2 ^ (n - S.max' hne + 1)) (β * 2 ^ (S.min' hne + 1)) ≠ 0) (t : Fin N) :
    ¬ ((α : ℝ) * 2 ^ (n - S.max' hne + 1) / 2 ^ (n + 1) ≤ (p t).1 ∧
        (p t).1 < ((α : ℝ) + 1) * 2 ^ (n - S.max' hne + 1) / 2 ^ (n + 1) ∧
        (β : ℝ) * 2 ^ (S.min' hne + 1) / 2 ^ (n + 1) ≤ (p t).2 ∧
        (p t).2 < ((β : ℝ) + 1) * 2 ^ (S.min' hne + 1) / 2 ^ (n + 1)) := by
  classical
  set a := S.min' hne
  set b := S.max' hne
  have haS : a ∈ S := S.min'_mem hne
  have hab : a ≤ b := S.le_max' a haS
  have hbn : b ≤ n := Nat.le_of_lt_succ (mem_range.mp (hS (S.max'_mem hne)))
  have han : a ≤ n := hab.trans hbn
  rw [F] at hF
  have hfa := (Finset.prod_ne_zero_iff.mp hF) a haS
  have hno : ¬ occ p n a
      (α * 2 ^ (n - b + 1) / 2 ^ (n + 1 - a))
      (β * 2 ^ (a + 1) / 2 ^ (a + 1)) := by
    intro ho
    apply hfa
    simp only [f, if_pos ho]
  have hi : α * 2 ^ (n - b + 1) / 2 ^ (n + 1 - a) = α / 2 ^ (b - a) := by
    have he : n + 1 - a = (b - a) + (n - b + 1) := by omega
    rw [he, pow_add (2 : ℕ) (b - a) (n - b + 1)]
    exact Nat.mul_div_mul_right _ _ (by positivity)
  have hj : β * 2 ^ (a + 1) / 2 ^ (a + 1) = β := by
    exact Nat.mul_div_cancel _ (by positivity)
  rw [hi, hj] at hno
  have hxpow : (2 : ℝ) ^ (n + 1) = 2 ^ b * 2 ^ (n - b + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hypow : (2 : ℝ) ^ (n + 1) = 2 ^ (n - a) * 2 ^ (a + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hx (z : ℝ) : z * 2 ^ (n - b + 1) / 2 ^ (n + 1) = z / 2 ^ b := by
    rw [hxpow]
    field_simp
  have hy (z : ℝ) : z * 2 ^ (a + 1) / 2 ^ (n + 1) = z / 2 ^ (n - a) := by
    rw [hypow]
    field_simp
  rintro ⟨hxl, hxu, hyl, hyu⟩
  rw [hx] at hxl hxu
  rw [hy] at hyl hyu
  have hlo : ((α / 2 ^ (b - a) : ℕ) : ℝ) * 2 ^ (b - a) ≤ (α : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self α (2 ^ (b - a))
  have hup : (α : ℝ) + 1 ≤ 2 ^ (b - a) * (((α / 2 ^ (b - a) : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ α (show 0 < 2 ^ (b - a) by positivity))
  have hpow : (2 : ℝ) ^ b = 2 ^ (b - a) * 2 ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  have hleft : ((α / 2 ^ (b - a) : ℕ) : ℝ) / 2 ^ a ≤ (α : ℝ) / 2 ^ b := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [hpow]
    nlinarith [mul_le_mul_of_nonneg_right hlo (show 0 ≤ (2 : ℝ) ^ a by positivity)]
  have hright : ((α : ℝ) + 1) / 2 ^ b ≤ (((α / 2 ^ (b - a) : ℕ) : ℝ) + 1) / 2 ^ a := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [hpow]
    nlinarith [mul_le_mul_of_nonneg_right hup (show 0 ≤ (2 : ℝ) ^ a by positivity)]
  exact hno ⟨t, hleft.trans hxl, hxu.trans_le hright, hyl, hyu⟩

/-- The discrepancy integrated against the Haar product of an empty block. -/
theorem block_D_haar {N : ℕ} (p : Fin N → ℝ × ℝ) (n cx cy α β : ℕ)
    (hemp : ∀ t : Fin N, ¬ ((α : ℝ) * 2 ^ (cx + 1) / 2 ^ (n + 1) ≤ (p t).1 ∧
        (p t).1 < ((α : ℝ) + 1) * 2 ^ (cx + 1) / 2 ^ (n + 1) ∧
        (β : ℝ) * 2 ^ (cy + 1) / 2 ^ (n + 1) ≤ (p t).2 ∧
        (p t).2 < ((β : ℝ) + 1) * 2 ^ (cy + 1) / 2 ^ (n + 1))) :
    ∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
      D p n (α * 2 ^ (cx + 1) + r) (β * 2 ^ (cy + 1) + q) *
        (hs cx (α * 2 ^ (cx + 1) + r) * hs cy (β * 2 ^ (cy + 1) + q))
      = -(N : ℝ) * (((2 : ℝ) ^ (cx + 1)) ^ 2 / 2 ^ (n + 3)) *
          (((2 : ℝ) ^ (cy + 1)) ^ 2 / 2 ^ (n + 3)) := by
  classical
  let ix : ℕ → ℕ := fun r => α * 2 ^ (cx + 1) + r
  let iy : ℕ → ℕ := fun q => β * 2 ^ (cy + 1) + q
  have hd (i j : ℕ) :
      D p n i j =
        (∑ t : Fin N, (if (p t).1 ≤ u n i then (1 : ℝ) else 0) *
          (if (p t).2 ≤ u n j then (1 : ℝ) else 0)) -
        (N : ℝ) * (u n i * u n j) := by
    unfold D
    congr 1
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t ht
    split_ifs <;> simp_all
  have hz (t : Fin N) :
      (∑ r ∈ range (2 ^ (cx + 1)),
        (if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) * hs cx (ix r)) *
      (∑ q ∈ range (2 ^ (cy + 1)),
        (if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0) * hs cy (iy q)) = 0 := by
    by_cases hx : (α : ℝ) * 2 ^ (cx + 1) / 2 ^ (n + 1) ≤ (p t).1 ∧
        (p t).1 < ((α : ℝ) + 1) * 2 ^ (cx + 1) / 2 ^ (n + 1)
    · have hy : ¬ ((β : ℝ) * 2 ^ (cy + 1) / 2 ^ (n + 1) ≤ (p t).2 ∧
          (p t).2 < ((β : ℝ) + 1) * 2 ^ (cy + 1) / 2 ^ (n + 1)) := by
        intro hy
        exact hemp t ⟨hx.1, hx.2, hy.1, hy.2⟩
      change _ * (∑ q ∈ range (2 ^ (cy + 1)),
        (if (p t).2 ≤ u n (β * 2 ^ (cy + 1) + q) then (1 : ℝ) else 0) *
          hs cy (β * 2 ^ (cy + 1) + q)) = 0
      rw [hs_sum_ind n cy β (p t).2 hy, mul_zero]
    · change (∑ r ∈ range (2 ^ (cx + 1)),
        (if (p t).1 ≤ u n (α * 2 ^ (cx + 1) + r) then (1 : ℝ) else 0) *
          hs cx (α * 2 ^ (cx + 1) + r)) * _ = 0
      rw [hs_sum_ind n cx α (p t).1 hx, zero_mul]
  have hc : (∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
      (∑ t : Fin N, (if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) *
        (if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0)) *
        (hs cx (ix r) * hs cy (iy q))) = 0 := by
    calc
      _ = ∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
          ∑ t : Fin N,
            ((if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) * hs cx (ix r)) *
            ((if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0) * hs cy (iy q)) := by
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t ht
        ring
      _ = ∑ r ∈ range (2 ^ (cx + 1)), ∑ t : Fin N,
          ∑ q ∈ range (2 ^ (cy + 1)),
            ((if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) * hs cx (ix r)) *
            ((if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0) * hs cy (iy q)) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact Finset.sum_comm
      _ = ∑ t : Fin N, ∑ r ∈ range (2 ^ (cx + 1)),
          ∑ q ∈ range (2 ^ (cy + 1)),
            ((if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) * hs cx (ix r)) *
            ((if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0) * hs cy (iy q)) :=
        Finset.sum_comm
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [← Finset.sum_mul_sum]
        exact hz t
  have hv : (∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
      (N : ℝ) * (u n (ix r) * u n (iy q)) * (hs cx (ix r) * hs cy (iy q))) =
      (N : ℝ) *
        (∑ r ∈ range (2 ^ (cx + 1)), u n (ix r) * hs cx (ix r)) *
        (∑ q ∈ range (2 ^ (cy + 1)), u n (iy q) * hs cy (iy q)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro q hq
    ring
  change (∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
    D p n (ix r) (iy q) * (hs cx (ix r) * hs cy (iy q))) = _
  simp_rw [hd, sub_mul, Finset.sum_sub_distrib]
  rw [hc, hv]
  dsimp only [ix, iy]
  rw [hs_sum_u, hs_sum_u]
  ring

/-! ## The three grid sums -/

theorem gsum_F_eq_zero {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range (n + 1)) (hne : S.Nonempty) : gsum n (F p n S) = 0 := by
  have hmin : S.min' hne ≤ n :=
    Nat.le_of_lt_succ (mem_range.mp (hS (min'_mem S hne)))
  rw [gsum_blocks n (n - S.max' hne) (S.min' hne) (Nat.sub_le _ _) hmin]
  apply Finset.sum_eq_zero
  intro α hα
  apply Finset.sum_eq_zero
  intro β hβ
  apply Finset.sum_eq_zero
  intro r hr
  calc
    (∑ q ∈ range (2 ^ (S.min' hne + 1)),
        F p n S (α * 2 ^ (n - S.max' hne + 1) + r)
          (β * 2 ^ (S.min' hne + 1) + q)) =
        ∑ q ∈ range (2 ^ (S.min' hne + 1)),
          (F p n S (α * 2 ^ (n - S.max' hne + 1))
            (β * 2 ^ (S.min' hne + 1)) *
            hs (n - S.max' hne) (α * 2 ^ (n - S.max' hne + 1) + r)) *
            hs (S.min' hne) (β * 2 ^ (S.min' hne + 1) + q) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [F_block p n S hS hne α β r q (mem_range.mp hr) (mem_range.mp hq)]
      exact (mul_assoc _ _ _).symm
    _ = 0 := by
      rw [← Finset.mul_sum, hs_sum_zero, mul_zero]

theorem gsum_D_f {N : ℕ} (p : Fin N → ℝ × ℝ) (n k : ℕ) (hk : k ≤ n) :
    gsum n (fun i j => D p n i j * f p n k i j) = (N : ℝ) / 4 * nEmpty p n k := by
  classical
  have hnk : n - (n - k) = k := by omega
  have hstep : n + 1 - k = n - k + 1 := by omega
  have hS : ({k} : Finset ℕ) ⊆ range (n + 1) := by
    simpa using Nat.lt_succ_of_le hk
  have hc (α β : ℕ) :
      f p n k (α * 2 ^ (n - k + 1)) (β * 2 ^ (k + 1)) =
        if occ p n k α β then 0 else -1 := by
    simp [f, hstep, hs_corner]
  have hb (α β r q : ℕ) (hr : r < 2 ^ (n - k + 1))
      (hq : q < 2 ^ (k + 1)) :
      f p n k (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q) =
        f p n k (α * 2 ^ (n - k + 1)) (β * 2 ^ (k + 1)) *
          (hs (n - k) (α * 2 ^ (n - k + 1) + r) *
            hs k (β * 2 ^ (k + 1) + q)) := by
    simpa [F] using F_block p n {k} hS (singleton_nonempty k) α β r q
      (by simpa using hr) (by simpa using hq)
  have hcoef :
      (((2 : ℝ) ^ (n - k + 1)) ^ 2 / 2 ^ (n + 3)) *
        (((2 : ℝ) ^ (k + 1)) ^ 2 / 2 ^ (n + 3)) = 1 / 4 := by
    have hp : (2 : ℝ) ^ (n - k + 1) * 2 ^ (k + 1) = 2 ^ (n + 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hd : (2 : ℝ) ^ (n + 3) = 2 ^ (n + 2) * 2 := by
      rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
    rw [div_mul_div_comm, ← mul_pow, hp, hd]
    field_simp
    <;> ring
  have hblock (α β : ℕ) :
      (∑ r ∈ range (2 ^ (n - k + 1)), ∑ q ∈ range (2 ^ (k + 1)),
        D p n (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q) *
          f p n k (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q)) =
        if ¬ occ p n k α β then (N : ℝ) / 4 else 0 := by
    have hfactor :
        (∑ r ∈ range (2 ^ (n - k + 1)), ∑ q ∈ range (2 ^ (k + 1)),
          D p n (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q) *
            f p n k (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q)) =
        f p n k (α * 2 ^ (n - k + 1)) (β * 2 ^ (k + 1)) *
          (∑ r ∈ range (2 ^ (n - k + 1)), ∑ q ∈ range (2 ^ (k + 1)),
            D p n (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q) *
              (hs (n - k) (α * 2 ^ (n - k + 1) + r) *
                hs k (β * 2 ^ (k + 1) + q))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      rw [hb α β r q (mem_range.mp hr) (mem_range.mp hq)]
      ring
    rw [hfactor]
    by_cases ho : occ p n k α β
    · simp [hc, ho]
    · have hempty := F_corner_ne_zero p n {k} hS (singleton_nonempty k) α β
        (by simpa [F, hc, ho])
      simp only [max'_singleton, min'_singleton] at hempty
      rw [block_D_haar p n (n - k) k α β hempty, hc]
      simp only [ho, if_false, not_false_eq_true, if_true]
      calc
        -1 * (-(N : ℝ) * (((2 : ℝ) ^ (n - k + 1)) ^ 2 / 2 ^ (n + 3)) *
            (((2 : ℝ) ^ (k + 1)) ^ 2 / 2 ^ (n + 3))) =
          N * ((((2 : ℝ) ^ (n - k + 1)) ^ 2 / 2 ^ (n + 3)) *
            (((2 : ℝ) ^ (k + 1)) ^ 2 / 2 ^ (n + 3))) := by ring
        _ = (N : ℝ) / 4 := by rw [hcoef]; ring
  rw [gsum_blocks n (n - k) k (Nat.sub_le n k) hk, hnk]
  simp_rw [hblock]
  rw [← sum_product']
  simp [nEmpty, sum_ite, mul_comm]

theorem nEmpty_ge {N : ℕ} (p : Fin N → ℝ × ℝ) (n k : ℕ) (hk : k ≤ n) :
    (2 : ℝ) ^ n - N ≤ nEmpty p n k := by
  classical
  let R := range (2 ^ k) ×ˢ range (2 ^ (n - k))
  let idx : Fin N → ℕ × ℕ := fun t =>
    (⌊(p t).1 * (2 : ℝ) ^ k⌋₊, ⌊(p t).2 * (2 : ℝ) ^ (n - k)⌋₊)
  have hfloor (a m : ℕ) (x : ℝ)
      (hlo : (a : ℝ) / 2 ^ m ≤ x)
      (hhi : x < ((a : ℝ) + 1) / 2 ^ m) :
      ⌊x * (2 : ℝ) ^ m⌋₊ = a := by
    have hpos : (0 : ℝ) < 2 ^ m := by positivity
    have hl : (a : ℝ) ≤ x * 2 ^ m := (div_le_iff₀ hpos).mp hlo
    have hu : x * 2 ^ m < (a : ℝ) + 1 := (lt_div_iff₀ hpos).mp hhi
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg a).trans hl)).mpr ⟨hl, hu⟩
  have hsub : R.filter (fun ab => occ p n k ab.1 ab.2) ⊆ univ.image idx := by
    intro ab hab
    obtain ⟨t, hxl, hxu, hyl, hyu⟩ := (mem_filter.mp hab).2
    apply mem_image.mpr
    refine ⟨t, mem_univ t, ?_⟩
    apply Prod.ext
    · exact hfloor ab.1 k (p t).1 hxl hxu
    · exact hfloor ab.2 (n - k) (p t).2 hyl hyu
  have hocc : (R.filter (fun ab => occ p n k ab.1 ab.2)).card ≤ N := by
    calc
      _ ≤ (univ.image idx).card := card_le_card hsub
      _ ≤ (univ : Finset (Fin N)).card := card_image_le
      _ = N := by simp
  have hcard : R.card = 2 ^ n := by
    dsimp [R]
    rw [card_product, card_range, card_range, ← pow_add, Nat.add_sub_of_le hk]
  have hsum : (R.filter (fun ab => occ p n k ab.1 ab.2)).card +
      nEmpty p n k = 2 ^ n := by
    rw [← hcard]
    exact card_filter_add_card_filter_not (s := R) (fun ab : ℕ × ℕ => occ p n k ab.1 ab.2)
  have hsumR : ((R.filter (fun ab => occ p n k ab.1 ab.2)).card : ℝ) +
      (nEmpty p n k : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hsum
  have hoccR : ((R.filter (fun ab => occ p n k ab.1 ab.2)).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hocc
  linarith

namespace CodexW68190

theorem powers (N n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    (2 : ℝ) ^ b * (2 ^ (n - a) *
      ((N : ℝ) * (((2 : ℝ) ^ (n - b + 1)) ^ 2 / 2 ^ (n + 3)) *
        (((2 : ℝ) ^ (a + 1)) ^ 2 / 2 ^ (n + 3)))) =
      (N : ℝ) * 2 ^ n / 4 * (1 / 2 : ℝ) ^ (b - a) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbn
  have hsub : a + s + d - a = s + d := by omega
  simp only [hsub, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
    pow_add, pow_one, div_pow, one_pow]
  field_simp
  <;> ring

end CodexW68190

theorem gsum_D_F_le {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range (n + 1))
    (hne : S.Nonempty) :
    |gsum n (fun i j => D p n i j * F p n S i j)| ≤ (N : ℝ) * 2 ^ n / 4 * spreadW S := by
  classical
  let a := S.min' hne
  let b := S.max' hne
  have hab : a ≤ b := Finset.min'_le S _ (Finset.max'_mem S hne)
  have hb : b ≤ n := by
    have h := hS (Finset.max'_mem S hne)
    simp only [Finset.mem_range] at h
    dsimp [b]
    omega
  have ha : a ≤ n := hab.trans hb
  let C : ℝ := (N : ℝ) * (((2 : ℝ) ^ (n - b + 1)) ^ 2 / 2 ^ (n + 3)) *
    (((2 : ℝ) ^ (a + 1)) ^ 2 / 2 ^ (n + 3))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hblock (α β : ℕ) :
      |∑ r ∈ range (2 ^ (n - b + 1)), ∑ q ∈ range (2 ^ (a + 1)),
        D p n (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q) *
          F p n S (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q)| ≤ C := by
    have heq :
        (∑ r ∈ range (2 ^ (n - b + 1)), ∑ q ∈ range (2 ^ (a + 1)),
          D p n (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q) *
            F p n S (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q)) =
        F p n S (α * 2 ^ (n - b + 1)) (β * 2 ^ (a + 1)) *
          (∑ r ∈ range (2 ^ (n - b + 1)), ∑ q ∈ range (2 ^ (a + 1)),
            D p n (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q) *
              (hs (n - b) (α * 2 ^ (n - b + 1) + r) *
                hs a (β * 2 ^ (a + 1) + q))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro q hq
      rw [F_block p n S hS hne α β r q (Finset.mem_range.mp hr) (Finset.mem_range.mp hq)]
      ring
    rw [heq]
    by_cases hF : F p n S (α * 2 ^ (n - b + 1)) (β * 2 ^ (a + 1)) = 0
    · simpa only [hF, zero_mul, abs_zero] using hC
    · rw [block_D_haar p n (n - b) a α β (F_corner_ne_zero p n S hS hne α β hF)]
      have hv : -(N : ℝ) * (((2 : ℝ) ^ (n - b + 1)) ^ 2 / 2 ^ (n + 3)) *
          (((2 : ℝ) ^ (a + 1)) ^ 2 / 2 ^ (n + 3)) = -C := by
        dsimp [C]
        ring
      rw [hv, abs_mul, abs_neg, abs_of_nonneg hC]
      exact mul_le_of_le_one_left hC (F_abs_le p n S _ _)
  rw [gsum_blocks n (n - b) a (Nat.sub_le n b) ha]
  calc
    _ ≤ ∑ α ∈ range (2 ^ (n - (n - b))), ∑ β ∈ range (2 ^ (n - a)),
        |∑ r ∈ range (2 ^ (n - b + 1)), ∑ q ∈ range (2 ^ (a + 1)),
          D p n (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q) *
            F p n S (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro α hα
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ range (2 ^ (n - (n - b))), ∑ β ∈ range (2 ^ (n - a)), C := by
      apply Finset.sum_le_sum
      intro α hα
      apply Finset.sum_le_sum
      intro β hβ
      exact hblock α β
    _ = (N : ℝ) * 2 ^ n / 4 * spreadW S := by
      have hnb : n - (n - b) = b := by omega
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, hnb]
      rw [spreadW, dif_pos hne]
      exact CodexW68190.powers N n a b hab hb

/-! ## Combinatorics of the expansion -/

theorem prod_expand (g : ℕ → ℝ) (γ : ℝ) (s : Finset ℕ) :
    ∏ k ∈ s, (1 + γ * g k) = ∑ S ∈ s.powerset, γ ^ S.card * ∏ k ∈ S, g k := by
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using
    (Finset.prod_one_add (f := fun k => γ * g k) s)

namespace CodexW1302

noncomputable def a (γ : ℝ) (n : ℕ) (S : Finset ℕ) : ℝ :=
  if h : S.Nonempty then γ ^ S.card * (1 / 2 : ℝ) ^ (n - S.min' h) else 0

noncomputable def b (γ : ℝ) (S : Finset ℕ) : ℝ :=
  if 2 ≤ S.card then γ ^ S.card * spreadW S else 0

lemma a_step (γ : ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) :
    a γ (n + 1) S = (1 / 2 : ℝ) * a γ n S := by
  classical
  by_cases h : S.Nonempty
  · have hm : S.min' h < n := mem_range.mp (hS (S.min'_mem h))
    have he : n + 1 - S.min' h = (n - S.min' h) + 1 := by omega
    simp only [a, dif_pos h, he, pow_succ]
    ring
  · simp [a, h]

lemma a_insert (γ : ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) :
    a γ (n + 1) (insert n S) =
      γ / 2 * a γ n S + if S = ∅ then γ / 2 else 0 := by
  classical
  have hn : n ∉ S := fun h => (notMem_range_self (n := n)) (hS h)
  by_cases h : S.Nonempty
  · have hm : S.min' h < n := mem_range.mp (hS (S.min'_mem h))
    have he : n + 1 - S.min' h = (n - S.min' h) + 1 := by omega
    have hmin : (insert n S).min' (insert_nonempty n S) = S.min' h := by
      rw [min'_insert n S h, min_eq_right (by omega)]
    simp only [a, dif_pos (insert_nonempty n S), dif_pos h, card_insert_of_notMem hn,
      hmin, he, pow_succ, if_neg h.ne_empty, add_zero]
    ring
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp h
    subst S
    simp [a, pow_one]
    ring

lemma b_insert (γ : ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) :
    b γ (insert n S) = γ * a γ n S := by
  classical
  have hn : n ∉ S := fun h => (notMem_range_self (n := n)) (hS h)
  by_cases h : S.Nonempty
  · have hm : S.min' h < n := mem_range.mp (hS (S.min'_mem h))
    have hx : S.max' h < n := mem_range.mp (hS (S.max'_mem h))
    have hc : 2 ≤ (insert n S).card := by
      rw [card_insert_of_notMem hn]
      have := h.card_pos
      omega
    have hmin : (insert n S).min' (insert_nonempty n S) = S.min' h := by
      rw [min'_insert n S h, min_eq_right (by omega)]
    have hmax : (insert n S).max' (insert_nonempty n S) = n := by
      rw [max'_insert n S h, max_eq_left (by omega)]
    rw [b, if_pos hc]
    simp only [spreadW, dif_pos (insert_nonempty n S), hmin, hmax,
      card_insert_of_notMem hn, a, dif_pos h, pow_succ]
    ring
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp h
    subst S
    simp [a, b]

lemma sums (n : ℕ) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    (∑ S ∈ (range n).powerset, a γ n S) ≤ γ / (1 - γ) ∧
    (∑ S ∈ (range n).powerset, b γ S) ≤ (n : ℝ) * γ ^ 2 / (1 - γ) := by
  classical
  have hd : 0 < 1 - γ := by linarith
  induction n with
  | zero =>
      simp only [range_zero, powerset_empty, sum_singleton, a, Finset.not_nonempty_empty,
        dite_false, b, card_empty, show ¬ 2 ≤ (0 : ℕ) by omega, if_false,
        Nat.cast_zero, zero_mul, zero_div, le_refl, and_true]
      exact div_nonneg h0 hd.le
  | succ n ih =>
      have ha : (∑ S ∈ (range (n + 1)).powerset, a γ (n + 1) S) =
          (1 + γ) / 2 * (∑ S ∈ (range n).powerset, a γ n S) + γ / 2 := by
        rw [range_add_one, sum_powerset_insert (notMem_range_self (n := n))]
        have hleft : (∑ S ∈ (range n).powerset, a γ (n + 1) S) =
            (1 / 2 : ℝ) * (∑ S ∈ (range n).powerset, a γ n S) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro S hS
          exact a_step γ n S (mem_powerset.mp hS)
        have hright : (∑ S ∈ (range n).powerset, a γ (n + 1) (insert n S)) =
            γ / 2 * (∑ S ∈ (range n).powerset, a γ n S) + γ / 2 := by
          calc
            _ = ∑ S ∈ (range n).powerset,
                (γ / 2 * a γ n S + if S = ∅ then γ / 2 else 0) := by
                  apply sum_congr rfl
                  intro S hS
                  exact a_insert γ n S (mem_powerset.mp hS)
            _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
        rw [hleft, hright]
        ring
      have hb : (∑ S ∈ (range (n + 1)).powerset, b γ S) =
          (∑ S ∈ (range n).powerset, b γ S) +
            γ * (∑ S ∈ (range n).powerset, a γ n S) := by
        rw [range_add_one, sum_powerset_insert (notMem_range_self (n := n)), mul_sum]
        congr 1
        apply sum_congr rfl
        intro S hS
        exact b_insert γ n S (mem_powerset.mp hS)
      constructor
      · rw [ha]
        calc
          _ ≤ (1 + γ) / 2 * (γ / (1 - γ)) + γ / 2 := by
            gcongr
            exact ih.1
          _ = γ / (1 - γ) := by field_simp; ring
      · rw [hb]
        calc
          _ ≤ (n : ℝ) * γ ^ 2 / (1 - γ) + γ * (γ / (1 - γ)) := by
            exact add_le_add ih.2 (mul_le_mul_of_nonneg_left ih.1 h0)
          _ = ((n + 1 : ℕ) : ℝ) * γ ^ 2 / (1 - γ) := by
            push_cast
            ring

end CodexW1302

theorem comb_bound (n : ℕ) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∑ S ∈ (range (n + 1)).powerset.filter (fun S => 2 ≤ S.card), γ ^ S.card * spreadW S
      ≤ (n + 1) * γ ^ 2 / (1 - γ) := by
  classical
  simpa only [CodexW1302.b, sum_filter, Nat.cast_add, Nat.cast_one] using
    (CodexW1302.sums (n + 1) γ h0 h1).2

/-! ## Assembly -/

theorem Phi_nonneg {N : ℕ} (p : Fin N → ℝ × ℝ) (n i j : ℕ) : 0 ≤ Phi p n i j := by
  unfold Phi
  apply Finset.prod_nonneg
  intro k hk
  have h := (abs_le.mp (f_abs_le p n k i j)).1
  linarith

theorem gsum_Phi {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) : gsum n (Phi p n) = 4 ^ (n + 1) := by
  classical
  have hexp (i j : ℕ) : Phi p n i j =
      ∑ S ∈ (range (n + 1)).powerset, (1 / 4 : ℝ) ^ S.card * F p n S i j := by
    exact prod_expand (fun k => f p n k i j) (1 / 4) (range (n + 1))
  calc
    gsum n (Phi p n) =
        ∑ S ∈ (range (n + 1)).powerset,
          (1 / 4 : ℝ) ^ S.card * gsum n (F p n S) := by
      simp only [gsum, hexp, Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := range (2 ^ (n + 1)))
        (t := (range (n + 1)).powerset)]
    _ = (1 / 4 : ℝ) ^ (∅ : Finset ℕ).card * gsum n (F p n ∅) := by
      apply Finset.sum_eq_single ∅
      · intro S hS hne
        rw [gsum_F_eq_zero p n S (Finset.mem_powerset.mp hS)
          (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
      · simp
    _ = 4 ^ (n + 1) := by
      simp only [Finset.card_empty, pow_zero, one_mul, F, Finset.prod_empty,
        gsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_one]
      rw [← mul_pow]
      norm_num

namespace CodexW93042

theorem split_sum (s : Finset ℕ) (v : Finset ℕ → ℝ) :
    (∑ S ∈ s.powerset, v S) = v ∅ + (∑ k ∈ s, v {k}) +
      ∑ S ∈ s.powerset.filter (fun S => 2 ≤ S.card), v S := by
  classical
  have hone : s.powerset.filter (fun S => S.card = 1) = s.powersetCard 1 := by
    ext S
    simp
  have he : (∑ S ∈ s.powerset, if S = ∅ then v S else 0) = v ∅ := by
    simp
  have hsingle : (∑ S ∈ s.powerset, if S.card = 1 then v S else 0) =
      ∑ k ∈ s, v {k} := by
    rw [← Finset.sum_filter, hone, Finset.powersetCard_one]
    simp
  rw [← he, ← hsingle, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hzero : S = ∅
  · simp [hzero]
  · by_cases hcard : S.card = 1
    · simp [hzero, hcard]
    · have htwo : 2 ≤ S.card := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hzero)
        omega
      simp [hzero, hcard, htwo]

theorem grid_sum (n : ℕ) (s : Finset (Finset ℕ))
    (c : Finset ℕ → ℝ) (g : Finset ℕ → ℕ → ℕ → ℝ) :
    gsum n (fun i j => ∑ S ∈ s, c S * g S i j) =
      ∑ S ∈ s, c S * gsum n (g S) := by
  unfold gsum
  calc
    _ = ∑ i ∈ range (2 ^ (n + 1)), ∑ S ∈ s,
        ∑ j ∈ range (2 ^ (n + 1)), c S * g S i j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ S ∈ s, ∑ i ∈ range (2 ^ (n + 1)),
        ∑ j ∈ range (2 ^ (n + 1)), c S * g S i j := Finset.sum_comm
    _ = _ := by simp_rw [← Finset.mul_sum]

end CodexW93042

theorem T_lower {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (h2 : 2 * N ≤ 2 ^ n) :
    ((n : ℝ) + 1) * N * 2 ^ n / 96 ≤ gsum n (fun i j => D p n i j * (Phi p n i j - 1)) := by
  classical
  let v : Finset ℕ → ℝ := fun S =>
    (1 / 4 : ℝ) ^ S.card * gsum n (fun i j => D p n i j * F p n S i j)
  have hexpand : gsum n (fun i j => D p n i j * Phi p n i j) =
      ∑ S ∈ (range (n + 1)).powerset, v S := by
    have hpoint (i j : ℕ) : D p n i j * Phi p n i j =
        ∑ S ∈ (range (n + 1)).powerset,
          (1 / 4 : ℝ) ^ S.card * (D p n i j * F p n S i j) := by
      unfold Phi
      rw [prod_expand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      unfold F
      ring
    simp_rw [hpoint]
    exact CodexW93042.grid_sum n _ _ _
  have htotal : gsum n (fun i j => D p n i j * (Phi p n i j - 1)) =
      (∑ k ∈ range (n + 1), v {k}) +
        ∑ S ∈ (range (n + 1)).powerset.filter (fun S => 2 ≤ S.card), v S := by
    have hempty : v ∅ = gsum n (D p n) := by simp [v, F]
    have hsub : gsum n (fun i j => D p n i j * (Phi p n i j - 1)) =
        gsum n (fun i j => D p n i j * Phi p n i j) - gsum n (D p n) := by
      simp [gsum, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hexpand, CodexW93042.split_sum, hempty]
    ring
  have h2r : 2 * (N : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsingle : ((n : ℝ) + 1) * N * 2 ^ n / 32 ≤
      ∑ k ∈ range (n + 1), v {k} := by
    have heach (k : ℕ) (hk : k ∈ range (n + 1)) :
        (N : ℝ) * 2 ^ n / 32 ≤ v {k} := by
      have hkn : k ≤ n := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have he := nEmpty_ge p n k hkn
      have hmul := mul_le_mul_of_nonneg_left he hN
      have hmul2 := mul_le_mul_of_nonneg_left h2r hN
      simp only [v, Finset.card_singleton, pow_one, F, Finset.prod_singleton]
      rw [gsum_D_f p n k hkn]
      nlinarith
    have hh := Finset.sum_le_sum heach
    simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_assoc, mul_div_assoc] using hh
  have htail : -(((n : ℝ) + 1) * N * 2 ^ n / 48) ≤
      ∑ S ∈ (range (n + 1)).powerset.filter (fun S => 2 ≤ S.card), v S := by
    have heach (S : Finset ℕ)
        (hS : S ∈ (range (n + 1)).powerset.filter (fun S => 2 ≤ S.card)) :
        -((N : ℝ) * 2 ^ n / 4) * ((1 / 4 : ℝ) ^ S.card * spreadW S) ≤ v S := by
      obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have habs := gsum_D_F_le p n S (Finset.mem_powerset.mp hsub) hne
      have hlow := (abs_le.mp habs).1
      have hmul := mul_le_mul_of_nonneg_left hlow
        (show 0 ≤ (1 / 4 : ℝ) ^ S.card by positivity)
      dsimp [v]
      nlinarith
    have hh := Finset.sum_le_sum heach
    rw [← Finset.mul_sum] at hh
    have hc := comb_bound n (1 / 4 : ℝ) (by norm_num) (by norm_num)
    have hm := mul_le_mul_of_nonpos_left hc
      (show -((N : ℝ) * 2 ^ n / 4) ≤ 0 from neg_nonpos.mpr (by positivity))
    calc
      _ = -((N : ℝ) * 2 ^ n / 4) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ 2 / (1 - 1 / 4)) := by ring
      _ ≤ _ := hm
      _ ≤ _ := hh
  rw [htotal]
  linarith

theorem T_upper {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (m : ℝ)
    (hm : ∀ i ∈ range (2 ^ (n + 1)), ∀ j ∈ range (2 ^ (n + 1)), |D p n i j| < m) :
    gsum n (fun i j => D p n i j * (Phi p n i j - 1)) < 2 * 4 ^ (n + 1) * m := by
  have hne : (range (2 ^ (n + 1))).Nonempty := by
    exact ⟨0, mem_range.mpr (by positivity)⟩
  have hcell : ∀ i ∈ range (2 ^ (n + 1)), ∀ j ∈ range (2 ^ (n + 1)),
      D p n i j * (Phi p n i j - 1) < m * (Phi p n i j + 1) := by
    intro i hi j hj
    have hphi := Phi_nonneg p n i j
    have habs : |Phi p n i j - 1| ≤ Phi p n i j + 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    calc
      D p n i j * (Phi p n i j - 1)
          ≤ |D p n i j * (Phi p n i j - 1)| := le_abs_self _
      _ = |D p n i j| * |Phi p n i j - 1| := abs_mul _ _
      _ ≤ |D p n i j| * (Phi p n i j + 1) :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ < m * (Phi p n i j + 1) :=
        mul_lt_mul_of_pos_right (hm i hi j hj) (by linarith)
  have hcount : gsum n (fun _ _ => (1 : ℝ)) = 4 ^ (n + 1) := by
    simp only [gsum, sum_const, card_range, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]
    norm_num
  calc
    gsum n (fun i j => D p n i j * (Phi p n i j - 1))
        < gsum n (fun i j => m * (Phi p n i j + 1)) := by
      apply Finset.sum_lt_sum_of_nonempty hne
      intro i hi
      exact Finset.sum_lt_sum_of_nonempty hne (fun j hj => hcell i hi j hj)
    _ = m * (gsum n (Phi p n) + gsum n (fun _ _ => (1 : ℝ))) := by
      simp only [gsum, mul_add, sum_add_distrib, mul_sum, mul_one]
    _ = 2 * 4 ^ (n + 1) * m := by
      rw [gsum_Phi, hcount]
      ring

/-- Halász's form of Schmidt's theorem on the grid: some anchored box has counting discrepancy at
least `(n + 1)/3072`. -/
theorem exists_big_D {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (h2 : 2 * N ≤ 2 ^ n)
    (h4 : 2 ^ n ≤ 4 * N) :
    ∃ i ∈ range (2 ^ (n + 1)), ∃ j ∈ range (2 ^ (n + 1)), ((n : ℝ) + 1) / 3072 ≤ |D p n i j| := by
  by_contra h
  push Not at h
  have hl := T_lower p n h2
  have hu := T_upper p n (((n : ℝ) + 1) / 3072) h
  have hp : (4 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    ring
  rw [hp] at hu
  have h4r : (2 : ℝ) ^ n ≤ 4 * (N : ℝ) := by
    exact_mod_cast h4
  have hm := mul_le_mul_of_nonneg_left h4r
    (show 0 ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ n by positivity)
  nlinarith

end Sol332167


/-! # mo-332167, part B: from the grid bound to `a(N)`, and the Hammersley upper bound -/

open Finset MeasureTheory

namespace Sol332167


/-! ## Lower bound -/

theorem u_mem (n i : ℕ) (hi : i < 2 ^ (n + 1)) : 0 ≤ u n i ∧ u n i ≤ 1 := by
  have hi' : (i : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast (Nat.succ_le_of_lt hi)
  unfold u
  constructor
  · positivity
  · apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ (n + 2))).2
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    linarith

theorem volume_rect (a₁ b₁ a₂ b₂ : ℝ) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) :
    (volume (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)).toReal = (b₁ - a₁) * (b₂ - a₂) := by
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h2)]

/-- Every term of the supremum defining `b` lies in `[0, 1]`. -/
theorem term_le_one {N : ℕ} (x : Fin N → ℝ × ℝ) (R : Set (ℝ × ℝ)) (hR : OMA.S_mo_332167.IsRect R) :
    |OMA.S_mo_332167.empMeas x R - (volume R).toReal| ≤ 1 := by
  have hcount : {i | x i ∈ R}.ncard ≤ N := by
    calc
      {i | x i ∈ R}.ncard ≤ (Set.univ : Set (Fin N)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
      _ = N := by simp
  have hemp0 : 0 ≤ OMA.S_mo_332167.empMeas x R := by
    unfold OMA.S_mo_332167.empMeas
    positivity
  have hemp1 : OMA.S_mo_332167.empMeas x R ≤ 1 := by
    unfold OMA.S_mo_332167.empMeas
    by_cases hN : N = 0
    · simp [hN]
    · have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
      apply (div_le_one hNp).2
      exact_mod_cast hcount
  rcases hR with ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂, rfl⟩
  rw [volume_rect a₁ b₁ a₂ b₂ hab₁ hab₂]
  have hv0 : 0 ≤ (b₁ - a₁) * (b₂ - a₂) :=
    mul_nonneg (sub_nonneg.mpr hab₁) (sub_nonneg.mpr hab₂)
  have hv1 : (b₁ - a₁) * (b₂ - a₂) ≤ 1 := by
    calc
      (b₁ - a₁) * (b₂ - a₂) ≤ 1 * 1 :=
        mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hab₂) (by norm_num)
      _ = 1 := by norm_num
  rw [abs_le]
  constructor <;> linarith

theorem b_ge_D {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ × ℝ) (hx : ∀ i, x i ∈ OMA.S_mo_332167.Q)
    (n i j : ℕ) (hi : i < 2 ^ (n + 1)) (hj : j < 2 ^ (n + 1)) :
    |D x n i j| / N ≤ OMA.S_mo_332167.b x := by
  classical
  have hui := u_mem n i hi
  have huj := u_mem n j hj
  let R : Set (ℝ × ℝ) := Set.Icc 0 (u n i) ×ˢ Set.Icc 0 (u n j)
  have hR : OMA.S_mo_332167.IsRect R :=
    ⟨0, u n i, 0, u n j, le_rfl, hui.1, hui.2,
      le_rfl, huj.1, huj.2, rfl⟩
  have hset : {t : Fin N | x t ∈ R} =
      (↑(univ.filter (fun t => (x t).1 ≤ u n i ∧ (x t).2 ≤ u n j)) : Set (Fin N)) := by
    ext t
    have hxt := hx t
    change (0 ≤ (x t).1 ∧ (x t).1 ≤ 1) ∧
      (0 ≤ (x t).2 ∧ (x t).2 ≤ 1) at hxt
    simp only [Set.mem_ofPred_eq, R, Set.mem_prod, Set.mem_Icc,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩,
      fun h => ⟨⟨hxt.1.1, h.1⟩, ⟨hxt.2.1, h.2⟩⟩⟩
  have hvol : (volume R).toReal = u n i * u n j := by
    simpa only [sub_zero] using volume_rect 0 (u n i) 0 (u n j) hui.1 huj.1
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have heq : |OMA.S_mo_332167.empMeas x R - (volume R).toReal| =
      |D x n i j| / N := by
    unfold OMA.S_mo_332167.empMeas
    rw [hset, Set.ncard_coe_finset, hvol]
    rw [← abs_of_pos hNp, ← abs_div]
    congr 1
    unfold D
    rw [abs_of_pos hNp]
    field_simp
  rw [← heq]
  exact le_ciSup
    (show BddAbove (Set.range (fun S : {S : Set (ℝ × ℝ) // OMA.S_mo_332167.IsRect S} =>
      |OMA.S_mo_332167.empMeas x S.1 - (volume S.1).toReal|)) from
      ⟨1, by rintro y ⟨S, rfl⟩; exact term_le_one x S.1 S.2⟩)
    ⟨R, hR⟩

theorem log_le_natlog (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ (Nat.log 2 N : ℝ) + 1 := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) N
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    Real.log N ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
      (Real.log_lt_log hpos hpow).le
    _ = ((Nat.log 2 N : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]
      simp
    _ ≤ ((Nat.log 2 N : ℝ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (Nat.log 2 N : ℝ) + 1 := mul_one _

theorem pow_bracket (N : ℕ) (hN : 1 ≤ N) :
    2 * N ≤ 2 ^ (Nat.log 2 N + 2) ∧ 2 ^ (Nat.log 2 N + 2) ≤ 4 * N := by
  have hlo := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  simp only [Nat.succ_eq_add_one, pow_succ] at hhi
  rw [show Nat.log 2 N + 2 = (Nat.log 2 N + 1) + 1 by omega]
  simp only [pow_succ]
  constructor <;> omega

theorem lower_bound (N : ℕ) (hN : 2 ≤ N) :
    1 / 3072 * Real.log N / N ≤ OMA.S_mo_332167.a N := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold OMA.S_mo_332167.a
  apply le_csInf
  · refine ⟨OMA.S_mo_332167.b (fun _ : Fin N => (0, 0)), ?_⟩
    refine ⟨⟨fun _ => (0, 0), ?_⟩, rfl⟩
    intro i
    norm_num [OMA.S_mo_332167.Q]
  · rintro _ ⟨x, rfl⟩
    let n := Nat.log 2 N + 2
    obtain ⟨h2, h4⟩ := pow_bracket N hN1
    obtain ⟨i, hi, j, hj, hD⟩ := exists_big_D x.val n h2 h4
    have hlog : Real.log N ≤ (n : ℝ) + 1 := by
      have h := log_le_natlog N hN1
      dsimp [n]
      push_cast
      linarith
    calc
      1 / 3072 * Real.log N / N ≤ ((n : ℝ) + 1) / 3072 / N := by
        apply div_le_div_of_nonneg_right _ hN0
        linarith
      _ ≤ |D x.val n i j| / N := div_le_div_of_nonneg_right hD hN0
      _ ≤ OMA.S_mo_332167.b x.val :=
        b_ge_D hN1 x.val x.property n i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

/-! ## Upper bound: the Hammersley set `(t/N, φ₂(t))` -/

/-- The Hammersley set with `N` points. -/
noncomputable def ham (N : ℕ) : Fin N → ℝ × ℝ := fun t => ((t : ℝ) / N, Halton.radInv 2 t)

theorem ham_mem (N : ℕ) (t : Fin N) : ham N t ∈ OMA.S_mo_332167.Q := by
  have hN : (0 : ℝ) < N := by
    exact_mod_cast (Nat.zero_lt_of_lt t.isLt)
  change (0 ≤ (t : ℝ) / N ∧ (t : ℝ) / N ≤ 1) ∧
    (0 ≤ Halton.radInv 2 t ∧ Halton.radInv 2 t ≤ 1)
  refine ⟨⟨div_nonneg (Nat.cast_nonneg t.val) hN.le, ?_⟩,
    Halton.radInv_nonneg (le_refl 2) t, (Halton.radInv_lt_one (le_refl 2) t).le⟩
  apply (div_le_one hN).2
  exact_mod_cast t.isLt.le

theorem window_x (N : ℕ) (hN : 1 ≤ N) (a₁ b₁ : ℝ) (h : 0 ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ 1) :
    ∃ L K : ℕ, L + K ≤ N ∧ |(K : ℝ) - N * (b₁ - a₁)| ≤ 1 ∧
      ∀ t : ℕ, t < N → ((a₁ ≤ (t : ℝ) / N ∧ (t : ℝ) / N ≤ b₁) ↔ (L ≤ t ∧ t < L + K)) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha0 : 0 ≤ (N : ℝ) * a₁ := mul_nonneg hpos.le h.1
  have hb0 : 0 ≤ (N : ℝ) * b₁ := mul_nonneg hpos.le (h.1.trans h.2.1)
  have hab : (N : ℝ) * a₁ ≤ N * b₁ :=
    mul_le_mul_of_nonneg_left h.2.1 hpos.le
  have hbN : (N : ℝ) * b₁ ≤ N := by
    simpa using mul_le_mul_of_nonneg_left h.2.2 hpos.le
  let L : ℕ := ⌈(N : ℝ) * a₁⌉₊
  let F : ℕ := ⌊(N : ℝ) * b₁⌋₊
  let U : ℕ := min N (F + 1)
  have hLN : L ≤ N := Nat.ceil_le.mpr (hab.trans hbN)
  have hLF : L ≤ F + 1 := by
    apply Nat.ceil_le.mpr
    have hf := Nat.lt_floor_add_one ((N : ℝ) * b₁)
    dsimp [F]
    push_cast
    linarith
  have hLU : L ≤ U := le_min hLN hLF
  have hUN : U ≤ N := min_le_left _ _
  have hUF : U ≤ F + 1 := min_le_right _ _
  have hUlow : (N : ℝ) * b₁ ≤ U := by
    rcases le_total N (F + 1) with hn | hf
    · simpa only [U, min_eq_left hn] using hbN
    · have hfloor := Nat.lt_floor_add_one ((N : ℝ) * b₁)
      simpa only [U, min_eq_right hf, Nat.cast_add, Nat.cast_one, F] using hfloor.le
  have hUhigh : (U : ℝ) ≤ N * b₁ + 1 := by
    have hu : (U : ℝ) ≤ (F : ℝ) + 1 := by exact_mod_cast hUF
    have hf : (F : ℝ) ≤ N * b₁ := Nat.floor_le hb0
    linarith
  have hLlow : (N : ℝ) * a₁ ≤ L := Nat.le_ceil _
  have hLhigh : (L : ℝ) < N * a₁ + 1 := Nat.ceil_lt_add_one ha0
  have hsum : L + (U - L) = U := Nat.add_sub_of_le hLU
  refine ⟨L, U - L, ?_, ?_, ?_⟩
  · simpa only [hsum] using hUN
  · rw [Nat.cast_sub hLU]
    apply abs_le.mpr
    constructor <;> nlinarith
  · intro t ht
    have hl : a₁ ≤ (t : ℝ) / N ↔ L ≤ t := by
      change a₁ ≤ (t : ℝ) / N ↔ ⌈(N : ℝ) * a₁⌉₊ ≤ t
      rw [Nat.ceil_le, le_div_iff₀ hpos, mul_comm a₁]
    have hr : (t : ℝ) / N ≤ b₁ ↔ t ≤ F := by
      change (t : ℝ) / N ≤ b₁ ↔ t ≤ ⌊(N : ℝ) * b₁⌋₊
      rw [Nat.le_floor_iff hb0, div_le_iff₀ hpos, mul_comm b₁]
    rw [hl, hr, hsum]
    dsimp [U]
    omega

theorem closed_window (L K : ℕ) (a₂ b₂ : ℝ) (h : 0 ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ 1) :
    |(((Ico L (L + K)).filter (fun i => a₂ ≤ Halton.radInv 2 i ∧ Halton.radInv 2 i ≤ b₂)).card : ℝ)
      - K * (b₂ - a₂)| ≤ 50 * Real.log (K + 2) := by
  classical
  let S := (Ico L (L + K)).filter
    (fun i => a₂ ≤ Halton.radInv 2 i ∧ Halton.radInv 2 i ≤ b₂)
  let T := (Ico L (L + K)).filter
    (fun i => a₂ ≤ Halton.radInv 2 i ∧ Halton.radInv 2 i < b₂)
  change |(S.card : ℝ) - K * (b₂ - a₂)| ≤ _
  have hlogtwo := Real.log_two_gt_d9
  have hlog : Real.log 2 ≤ Real.log ((K : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg K (α := ℝ)])
  have hcount : S.card ≤ K := by
    have hc := Finset.card_filter_le (Ico L (L + K))
      (fun i => a₂ ≤ Halton.radInv 2 i ∧ Halton.radInv 2 i ≤ b₂)
    simpa [S, Nat.card_Ico] using hc
  by_cases hK : K ≤ 1
  · have hcountR : (S.card : ℝ) ≤ K := by exact_mod_cast hcount
    have hKR : (K : ℝ) ≤ 1 := by exact_mod_cast hK
    have hv0 : 0 ≤ (K : ℝ) * (b₂ - a₂) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.2.1)
    have hv1 : (K : ℝ) * (b₂ - a₂) ≤ K := by
      nlinarith [Nat.cast_nonneg K (α := ℝ)]
    apply abs_le.mpr
    constructor <;> nlinarith [Nat.cast_nonneg S.card (α := ℝ)]
  · have hK2 : 2 ≤ K := by omega
    have hcop : Pairwise (fun i j : Fin 1 => Nat.Coprime
        ((fun _ : Fin 1 => 2) i) ((fun _ : Fin 1 => 2) j)) := by
      intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
    have hp : ∀ i : Fin 1, K ≤ (2 : ℕ) ^ (Nat.log 2 K + 1) := by
      intro i
      exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K).le
    have hh := (Halton.box_error (fun _ : Fin 1 => 2) (by simp) hcop
      (fun _ => Nat.log 2 K + 1) L K hp (fun _ => a₂) (fun _ => b₂)
      (fun _ => h)).trans (Halton.final_estimate (fun _ : Fin 1 => 2) (by simp) hK2)
    have herr : |(T.card : ℝ) - K * (b₂ - a₂)| ≤
        Halton.constC (fun _ : Fin 1 => 2) * Real.log K := by
      simpa [T, Fin.prod_univ_one] using hh
    have hconst : Halton.constC (fun _ : Fin 1 => 2) ≤ 40 := by
      have hlpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have heq : Halton.constC (fun _ : Fin 1 => 2) = 24 / Real.log 2 := by
        simp [Halton.constC, Fin.prod_univ_one]
        ring
      rw [heq, div_le_iff₀ hlpos]
      nlinarith
    have hlogK0 : 0 ≤ Real.log (K : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
    have herr' : |(T.card : ℝ) - K * (b₂ - a₂)| ≤ 40 * Real.log K :=
      herr.trans (mul_le_mul_of_nonneg_right hconst hlogK0)
    have hsub : T ⊆ S := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi, ha, hb⟩
      exact Finset.mem_filter.mpr ⟨hi, ha, hb.le⟩
    have hdiff : (S \ T).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have hi' := Finset.mem_sdiff.mp hi
      have hj' := Finset.mem_sdiff.mp hj
      have hei : Halton.radInv 2 i = b₂ := by
        have his := Finset.mem_filter.mp hi'.1
        have hit : ¬ Halton.radInv 2 i < b₂ := by
          intro hit
          exact hi'.2 (Finset.mem_filter.mpr ⟨his.1, his.2.1, hit⟩)
        exact le_antisymm his.2.2 (le_of_not_gt hit)
      have hej : Halton.radInv 2 j = b₂ := by
        have hjs := Finset.mem_filter.mp hj'.1
        have hjt : ¬ Halton.radInv 2 j < b₂ := by
          intro hjt
          exact hj'.2 (Finset.mem_filter.mpr ⟨hjs.1, hjs.2.1, hjt⟩)
        exact le_antisymm hjs.2.2 (le_of_not_gt hjt)
      exact Halton.radInv_injective (by norm_num : 2 ≤ 2) (hei.trans hej.symm)
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hlo : (T.card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card hsub
    have hhi : (S.card : ℝ) ≤ T.card + 1 := by
      exact_mod_cast (show S.card ≤ T.card + 1 by omega)
    have hlogK : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) + 2) :=
      Real.log_le_log (by exact_mod_cast (show 0 < K by omega)) (by linarith)
    obtain ⟨he1, he2⟩ := abs_le.mp herr'
    apply abs_le.mpr
    constructor <;> nlinarith

theorem ham_count (N : ℕ) (a₁ b₁ a₂ b₂ : ℝ) (L K : ℕ) (hLK : L + K ≤ N)
    (hw : ∀ t : ℕ, t < N → ((a₁ ≤ (t : ℝ) / N ∧ (t : ℝ) / N ≤ b₁) ↔ (L ≤ t ∧ t < L + K))) :
    ({t : Fin N | ham N t ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂}.ncard : ℝ) =
      (((Ico L (L + K)).filter (fun i => a₂ ≤ Halton.radInv 2 i ∧ Halton.radInv 2 i ≤ b₂)).card : ℝ) := by
  classical
  have hmem (t : Fin N) :
      ham N t ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ↔
        (L ≤ t.val ∧ t.val < L + K) ∧
          (a₂ ≤ Halton.radInv 2 t.val ∧ Halton.radInv 2 t.val ≤ b₂) := by
    change ((a₁ ≤ (t.val : ℝ) / N ∧ (t.val : ℝ) / N ≤ b₁) ∧
      (a₂ ≤ Halton.radInv 2 t.val ∧ Halton.radInv 2 t.val ≤ b₂)) ↔ _
    rw [hw t.val t.isLt]
  rw [Set.ncard_eq_toFinset_card']
  apply congrArg (fun n : ℕ => (n : ℝ))
  refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
  · intro t ht
    have ht0 : t ∈ {t : Fin N | ham N t ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂} :=
      Set.mem_toFinset.mp ht
    have ht' := (hmem t).mp ht0
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ht'.1, ht'.2⟩
  · intro t ht u hu htu
    exact Fin.ext htu
  · intro i hi
    obtain ⟨hiw, hiy⟩ := Finset.mem_filter.mp hi
    obtain ⟨hLi, hiLK⟩ := Finset.mem_Ico.mp hiw
    let t : Fin N := ⟨i, lt_of_lt_of_le hiLK hLK⟩
    refine ⟨t, ?_, rfl⟩
    apply Set.mem_toFinset.mpr
    exact (hmem t).mpr ⟨⟨hLi, hiLK⟩, hiy⟩

theorem ham_rect (N : ℕ) (hN : 2 ≤ N) (R : Set (ℝ × ℝ)) (hR : OMA.S_mo_332167.IsRect R) :
    |OMA.S_mo_332167.empMeas (ham N) R - (volume R).toReal| ≤ 110 * Real.log N / N := by
  classical
  rcases hR with ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂, rfl⟩
  obtain ⟨L, K, hLK, hK, hw⟩ :=
    window_x N (by omega) a₁ b₁ ⟨ha₁, hab₁, hb₁⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNtwo : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hKN : (K : ℝ) ≤ N := by exact_mod_cast (show K ≤ N by omega)
  have hv0 : 0 ≤ b₂ - a₂ := sub_nonneg.mpr hab₂
  have hv1 : b₂ - a₂ ≤ 1 := by linarith
  let c : ℝ := (((Ico L (L + K)).filter
    (fun i => a₂ ≤ Halton.radInv 2 i ∧ Halton.radInv 2 i ≤ b₂)).card : ℝ)
  have hc : |c - (K : ℝ) * (b₂ - a₂)| ≤ 50 * Real.log (K + 2) :=
    closed_window L K a₂ b₂ ⟨ha₂, hab₂, hb₂⟩
  have herr : |((K : ℝ) - N * (b₁ - a₁)) * (b₂ - a₂)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hv0]
    calc
      _ ≤ 1 * (b₂ - a₂) := mul_le_mul_of_nonneg_right hK hv0
      _ ≤ 1 := by simpa using hv1
  have hcount : |c - (N : ℝ) * ((b₁ - a₁) * (b₂ - a₂))| ≤
      50 * Real.log (K + 2) + 1 := by
    calc
      _ = |(c - (K : ℝ) * (b₂ - a₂)) +
          ((K : ℝ) - N * (b₁ - a₁)) * (b₂ - a₂)| := by congr 1; ring
      _ ≤ |c - (K : ℝ) * (b₂ - a₂)| +
          |((K : ℝ) - N * (b₁ - a₁)) * (b₂ - a₂)| := abs_add_le _ _
      _ ≤ _ := add_le_add hc herr
  have hlogN : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) hNtwo
  have hlogK : Real.log ((K : ℝ) + 2) ≤ 2 * Real.log N := by
    calc
      _ ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log N :=
        Real.log_mul (by norm_num) (ne_of_gt hNp)
      _ ≤ _ := by linarith
  have hloglow : 1 ≤ 10 * Real.log N := by
    have htwo := Real.log_two_gt_d9
    linarith
  have hbound : |c - (N : ℝ) * ((b₁ - a₁) * (b₂ - a₂))| ≤
      110 * Real.log N := by
    linarith
  rw [OMA.S_mo_332167.empMeas, volume_rect a₁ b₁ a₂ b₂ hab₁ hab₂,
    ham_count N a₁ b₁ a₂ b₂ L K hLK hw]
  change |c / (N : ℝ) - (b₁ - a₁) * (b₂ - a₂)| ≤ _
  calc
    _ = |(c - (N : ℝ) * ((b₁ - a₁) * (b₂ - a₂))) / N| := by
      congr 1
      field_simp
    _ = |c - (N : ℝ) * ((b₁ - a₁) * (b₂ - a₂))| / N := by
      rw [abs_div, abs_of_pos hNp]
    _ ≤ _ := div_le_div_of_nonneg_right hbound hNp.le

theorem upper_bound (N : ℕ) (hN : 2 ≤ N) : OMA.S_mo_332167.a N ≤ 110 * Real.log N / N := by
  have hb : ∀ x : Fin N → ℝ × ℝ, 0 ≤ OMA.S_mo_332167.b x := by
    intro x
    exact Real.iSup_nonneg (fun R => abs_nonneg _)
  have hlow : BddBelow (Set.range (fun x :
      {x : Fin N → ℝ × ℝ // ∀ i, x i ∈ OMA.S_mo_332167.Q} =>
        OMA.S_mo_332167.b x.1)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨x, rfl⟩
    exact hb x.1
  have hrect : OMA.S_mo_332167.IsRect
      (Set.Icc (0 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 0) := by
    exact ⟨0, 0, 0, 0, by norm_num⟩
  calc
    OMA.S_mo_332167.a N ≤ OMA.S_mo_332167.b (ham N) :=
      ciInf_le hlow ⟨ham N, ham_mem N⟩
    _ ≤ 110 * Real.log N / N := by
      unfold OMA.S_mo_332167.b
      apply csSup_le
      · exact ⟨_, Set.mem_range_self ⟨_, hrect⟩⟩
      · rintro y ⟨R, rfl⟩
        exact ham_rect N hN R.1 R.2

end Sol332167

theorem OMA.solution : type_of% @OMA.S_mo_332167.main :=
  ⟨1 / 3072, 110, by norm_num, fun N hN => ⟨Sol332167.lower_bound N hN, Sol332167.upper_bound N hN⟩⟩
