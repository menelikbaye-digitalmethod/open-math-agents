import OMAStatements.S_arxiv_2404_18237

-- Problem: Torus Queen Independence
-- Upstream: formal-conjectures statements/arxiv-2404.18237.lean:0 (declaration OMA.S_arxiv_2404_18237.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)

/-!
The argument follows the necessity proof in Z. Halberstam, M. Lee and C. Schildkraut,
Modular n-queens in higher dimensions, arXiv:2611.14754 (Section 3). Write `S` for a set of
`n ^ (d - 1)` conflict-free queens and `p < 2 ^ d` for a prime dividing `n`.

* Every line `x + j v` with `v ∈ {-1, 0, 1}^d` nonzero meets `S` exactly once, so the Fourier
  coefficient of `S` at `ξ ≠ 0` vanishes whenever `ξ` is orthogonal to some such `v`.
* Pick `p + 1` distinct `0/1` vectors `y_i` and let `g` count the representations of a point as
  a sum of `n - p` of them. Its Fourier coefficient at `ξ` is the complete homogeneous sum of
  degree `n - p` of the values `λ_i = ψ(⟨ξ, y_i⟩)`, which vanishes when the `λ_i` are distinct
  `n`-th roots of unity.
* Summing the product of the two transforms over all `ξ` gives
  `n ^ d * N = n ^ (d - 1) * choose n p` for a natural number `N`, so `n ∣ choose n p`,
  which is impossible when `p ∣ n` (Lucas).
-/

namespace OMAQueens

open Finset OMA.S_arxiv_2404_18237

/-! ## Complete homogeneous sums -/

/-- `hh l m` is the complete homogeneous symmetric polynomial of degree `m` evaluated at the
entries of `l`. -/
def hh : List ℂ → ℕ → ℂ
  | [] => fun m => if m = 0 then 1 else 0
  | a :: l => fun m => Nat.rec (motive := fun _ => ℂ) 1 (fun k acc => a * acc + hh l (k + 1)) m

theorem hh_nil (m : ℕ) : hh [] m = if m = 0 then 1 else 0 := rfl

theorem hh_cons_zero (a : ℂ) (l : List ℂ) : hh (a :: l) 0 = 1 := rfl

theorem hh_cons_succ (a : ℂ) (l : List ℂ) (m : ℕ) :
    hh (a :: l) (m + 1) = a * hh (a :: l) m + hh l (m + 1) := rfl

theorem hh_single (a : ℂ) : ∀ m : ℕ, hh [a] m = a ^ m
  | 0 => by rw [hh_cons_zero, pow_zero]
  | m + 1 => by rw [hh_cons_succ, hh_single a m, hh_nil, if_neg (by omega), pow_succ]; ring

theorem hh_sub (l : List ℂ) (a b : ℂ) : ∀ m : ℕ,
    (a - b) * hh (a :: b :: l) m = hh (a :: l) (m + 1) - hh (b :: l) (m + 1)
  | 0 => by
      rw [hh_cons_zero, hh_cons_succ, hh_cons_succ, hh_cons_zero, hh_cons_zero]; ring
  | m + 1 => by
      have ih := hh_sub l a b m
      rw [hh_cons_succ a (b :: l) m, hh_cons_succ a l (m + 1), hh_cons_succ b l (m + 1)]
      linear_combination a * ih

theorem hh_vanish (N : ℕ) : ∀ (Z : List ℂ) (a b : ℂ) (m : ℕ), (a :: b :: Z).Nodup →
    (∀ z ∈ a :: b :: Z, z ^ N = 1) → m + Z.length + 1 = N → hh (a :: b :: Z) m = 0
  | [], a, b, m, hnd, hz, hm => by
      have hab : a ≠ b := by simpa using hnd
      have h1 := hh_sub [] a b m
      rw [hh_single, hh_single] at h1
      have hN : m + 1 = N := by simpa using hm
      rw [hN, hz a (by simp), hz b (by simp), sub_self] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (sub_eq_zero.mp h) hab
      · exact h
  | c :: Z, a, b, m, hnd, hz, hm => by
      have hab : a ≠ b := by
        intro h; subst h; simp at hnd
      have h1 := hh_sub (c :: Z) a b m
      have hlen : (m + 1) + Z.length + 1 = N := by simp at hm; omega
      have hnd1 : (a :: c :: Z).Nodup := hnd.sublist (by simp)
      have hnd2 : (b :: c :: Z).Nodup := hnd.of_cons
      have h2 := hh_vanish N Z a c (m + 1) hnd1 (fun z hz' => hz z (by simp at hz' ⊢; tauto)) hlen
      have h3 := hh_vanish N Z b c (m + 1) hnd2 (fun z hz' => hz z (by simp at hz' ⊢; tauto)) hlen
      rw [h2, h3, sub_self] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (sub_eq_zero.mp h) hab
      · exact h

theorem hh_vanish' (N : ℕ) (L : List ℂ) (hL : 2 ≤ L.length) (hnd : L.Nodup)
    (hz : ∀ z ∈ L, z ^ N = 1) (m : ℕ) (hm : m + L.length = N + 1) : hh L m = 0 := by
  rcases L with _ | ⟨a, _ | ⟨b, Z⟩⟩
  · simp at hL
  · simp at hL
  · exact hh_vanish N Z a b m hnd hz (by simp at hm; omega)

/-! ## Characters of `(ZMod n)^d` -/

variable {n d : ℕ}

/-- The standard bilinear pairing on `(ZMod n)^d`. -/
def dot (ξ x : Fin d → ZMod n) : ZMod n := ∑ i, ξ i * x i

/-- The character `x ↦ exp(2πi ⟨ξ, x⟩ / n)`. -/
noncomputable def ee [NeZero n] (ξ x : Fin d → ZMod n) : ℂ := ZMod.stdAddChar (dot ξ x)

theorem psi_sum [NeZero n] {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod n) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem ee_add [NeZero n] (ξ x y : Fin d → ZMod n) : ee ξ (x + y) = ee ξ x * ee ξ y := by
  unfold ee dot
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_add]

theorem ee_zero_left [NeZero n] (x : Fin d → ZMod n) : ee 0 x = 1 := by
  simp [ee, dot]

theorem ee_zero_right [NeZero n] (ξ : Fin d → ZMod n) : ee ξ 0 = 1 := by
  simp [ee, dot]

theorem ee_comm [NeZero n] (ξ x : Fin d → ZMod n) : ee ξ x = ee x ξ := by
  simp only [ee, dot, mul_comm]

theorem dot_sub (ξ a b : Fin d → ZMod n) : dot ξ (a - b) = dot ξ a - dot ξ b := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

theorem sum_ee [NeZero n] (x : Fin d → ZMod n) :
    ∑ ξ, ee ξ x = if x = 0 then (n : ℂ) ^ d else 0 := by
  have h1 : ∀ ξ : Fin d → ZMod n, ee ξ x = ∏ i, (ZMod.stdAddChar (ξ i * x i) : ℂ) :=
    fun ξ => psi_sum _ _
  simp_rw [h1]
  rw [show (∑ ξ : Fin d → ZMod n, ∏ i, (ZMod.stdAddChar (ξ i * x i) : ℂ)) =
      ∏ i, ∑ t : ZMod n, (ZMod.stdAddChar (t * x i) : ℂ) from
      (Fintype.prod_sum (fun i (t : ZMod n) => (ZMod.stdAddChar (t * x i) : ℂ))).symm]
  have h2 : ∀ i, ∑ t : ZMod n, (ZMod.stdAddChar (t * x i) : ℂ) =
      if x i = 0 then (n : ℂ) else 0 := by
    intro i
    rw [AddChar.sum_mulShift (x i) (ZMod.isPrimitive_stdAddChar n)]
    split_ifs <;> simp [ZMod.card]
  simp_rw [h2]
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem sum_ee_right [NeZero n] (ξ : Fin d → ZMod n) (hξ : ξ ≠ 0) : ∑ x, ee ξ x = 0 := by
  simp_rw [ee_comm ξ]
  rw [sum_ee, if_neg hξ]

theorem ee_line [NeZero n] (ξ v x : Fin d → ZMod n) (j : ZMod n) (h : dot ξ v = 0) :
    ee ξ (x + j • v) = ee ξ x := by
  rw [ee_add]
  have : dot ξ (j • v) = j * dot ξ v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [show ee ξ (j • v) = 1 by rw [ee, this, h, mul_zero, AddChar.map_zero_eq_one], mul_one]

/-! ## Lines meet a maximal configuration exactly once -/

theorem line_card [NeZero n] (S : Finset (Fin d → ZMod n)) (hS : ConflictFree n d S)
    (hcard : S.card = n ^ (d - 1)) (hd : 1 ≤ d) (v : Fin d → ZMod n)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (k : Fin d) (hk : v k = 1 ∨ v k = -1)
    (x : Fin d → ZMod n) : (univ.filter (fun j : ZMod n => x + j • v ∈ S)).card = 1 := by
  have inj : ∀ j₁ j₂ : ZMod n, j₁ • v = j₂ • v → j₁ = j₂ := by
    intro j₁ j₂ h
    have := congrFun h k
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rcases hk with hk | hk <;> rw [hk] at this <;> simpa using this
  have le1 : ∀ x : Fin d → ZMod n, (univ.filter (fun j : ZMod n => x + j • v ∈ S)).card ≤ 1 := by
    intro x
    rw [Finset.card_le_one]
    intro j₁ h₁ j₂ h₂
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    by_contra hne
    apply hS _ h₁ _ h₂
    · intro heq; exact hne (inj _ _ (add_left_cancel heq))
    · exact ⟨j₂ - j₁, v, hv, by rw [sub_smul]; abel⟩
  have hshift : ∀ j : ZMod n,
      ∑ x : Fin d → ZMod n, (if x + j • v ∈ S then 1 else 0) = S.card := by
    intro j
    rw [Fintype.sum_equiv (Equiv.addRight (j • v)) (fun x => if x + j • v ∈ S then 1 else 0)
      (fun y => if y ∈ S then 1 else 0) (fun x => rfl)]
    simp
  have hsum : ∑ x : Fin d → ZMod n, (univ.filter (fun j : ZMod n => x + j • v ∈ S)).card =
      ∑ x : Fin d → ZMod n, 1 := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    simp_rw [hshift]
    rw [sum_const, sum_const, card_univ, card_univ, ZMod.card, hcard, smul_eq_mul, smul_eq_mul,
      mul_one, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ']
    congr 1
    omega
  exact (Finset.sum_eq_sum_iff_of_le (fun x _ => le1 x)).mp hsum x (mem_univ x)

theorem shat_zero [NeZero n] (S : Finset (Fin d → ZMod n)) (hS : ConflictFree n d S)
    (hcard : S.card = n ^ (d - 1)) (hd : 1 ≤ d) (ξ : Fin d → ZMod n) (hξ : ξ ≠ 0)
    (v : Fin d → ZMod n) (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (k : Fin d)
    (hk : v k = 1 ∨ v k = -1) (horth : dot ξ v = 0) : ∑ x ∈ S, ee ξ x = 0 := by
  have hF : ∑ x ∈ S, ee ξ x = ∑ x, if x ∈ S then ee ξ x else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  have h1 : ∀ j : ZMod n, ∑ x, (if x + j • v ∈ S then ee ξ x else 0) = ∑ x ∈ S, ee ξ x := by
    intro j
    rw [hF]
    exact Fintype.sum_equiv (Equiv.addRight (j • v)) _ _
      (fun x => by simp only [Equiv.coe_addRight, ee_line ξ v x j horth])
  have h2 : ∑ j : ZMod n, ∑ x, (if x + j • v ∈ S then ee ξ x else 0) =
      ∑ x, ee ξ x * ((univ.filter (fun j : ZMod n => x + j • v ∈ S)).card : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [line_card S hS hcard hd v hv k hk, h1] at h2
  simp only [Nat.cast_one, mul_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h2
  rw [sum_ee_right ξ hξ] at h2
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact (mul_eq_zero.mp h2).resolve_left hn

/-! ## The auxiliary counting function -/

/-- `gg l m z` counts the ways of writing `z` as a sum of `m` entries of `l`, with repetition
and without order. -/
def gg : List (Fin d → ZMod n) → ℕ → (Fin d → ZMod n) → ℕ
  | [] => fun m z => if m = 0 ∧ z = 0 then 1 else 0
  | a :: l => fun m => Nat.rec (motive := fun _ => (Fin d → ZMod n) → ℕ)
      (fun z => if z = 0 then 1 else 0) (fun k acc z => acc (z - a) + gg l (k + 1) z) m

theorem gg_nil (m : ℕ) (z : Fin d → ZMod n) :
    gg [] m z = if m = 0 ∧ z = 0 then 1 else 0 := rfl

theorem gg_cons_zero (a : Fin d → ZMod n) (l : List (Fin d → ZMod n)) (z : Fin d → ZMod n) :
    gg (a :: l) 0 z = if z = 0 then 1 else 0 := rfl

theorem gg_cons_succ (a : Fin d → ZMod n) (l : List (Fin d → ZMod n)) (m : ℕ)
    (z : Fin d → ZMod n) : gg (a :: l) (m + 1) z = gg (a :: l) m (z - a) + gg l (m + 1) z := rfl

theorem ghat [NeZero n] (ξ : Fin d → ZMod n) (l : List (Fin d → ZMod n)) :
    ∀ m, ∑ z, (gg l m z : ℂ) * ee ξ z = hh (l.map (ee ξ)) m := by
  induction l with
  | nil =>
      intro m
      cases m with
      | zero => simp [gg_nil, hh_nil, ee_zero_right]
      | succ m => simp [gg_nil, hh_nil]
  | cons a l ihl =>
      intro m
      induction m with
      | zero => simp [gg_cons_zero, hh_cons_zero, ee_zero_right]
      | succ m ihm =>
          rw [List.map_cons] at ihm ⊢
          rw [hh_cons_succ, ← ihm, ← ihl (m + 1)]
          simp only [gg_cons_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.subRight a) _ _ (fun z => ?_)
          have : ee ξ z = ee ξ (z - a) * ee ξ a := by rw [← ee_add, sub_add_cancel]
          simp only [Equiv.subRight_apply]
          rw [this]
          ring

theorem gg_card [NeZero n] (l : List (Fin d → ZMod n)) :
    ∀ m, ∑ z, gg l m z = (m + l.length - 1).choose m := by
  induction l with
  | nil =>
      intro m
      cases m with
      | zero => simp [gg_nil]
      | succ m => simp [gg_nil]
  | cons a l ihl =>
      intro m
      induction m with
      | zero => simp [gg_cons_zero]
      | succ m ihm =>
          simp only [gg_cons_succ, Finset.sum_add_distrib]
          rw [Fintype.sum_equiv (Equiv.subRight a) (fun z => gg (a :: l) m (z - a))
            (fun z => gg (a :: l) m z) (fun z => rfl), ihm, ihl (m + 1)]
          simp only [List.length_cons]
          rw [show m + (l.length + 1) - 1 = m + l.length by omega,
            show m + 1 + l.length - 1 = m + l.length by omega,
            show m + 1 + (l.length + 1) - 1 = m + l.length + 1 by omega,
            Nat.choose_succ_succ]

/-! ## The arithmetic contradiction -/

theorem not_dvd_choose {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : 0 < n) :
    ¬ n ∣ n.choose p := by
  rintro ⟨c, hc⟩
  obtain ⟨q, rfl⟩ := hpn
  have hp2 := hp.two_le
  have hq : 0 < q := Nat.pos_of_mul_pos_left hn
  have e3 : p * q - 1 = p - 1 + p * (q - 1) := by
    have : p * q = p * (q - 1) + p := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have key := Nat.add_one_mul_choose_eq (p * q - 1) (p - 1)
  rw [show p * q - 1 + 1 = p * q by omega, show p - 1 + 1 = p by omega, hc] at key
  have hdiv : (p * q - 1).choose (p - 1) = c * p := by
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [key]; ring
  have := Fact.mk hp
  have L := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * q - 1) (k := p - 1)
    (p := p)
  have m1 : (p - 1 + p * (q - 1)) % p = p - 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have m2 : (p - 1 + p * (q - 1)) / p = q - 1 := by
    rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have m3 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have m4 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv, e3, m1, m2, m3, m4, Nat.choose_self, Nat.choose_zero_right, mul_one] at L
  unfold Nat.ModEq at L
  rw [Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega : 1 < p)] at L
  exact absurd L (by norm_num)

/-! ## The theorem -/

theorem queens : ∀ n d : ℕ, 0 < n → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p < 2 ^ d) →
    ¬ ∃ S : Finset (Fin d → ZMod n), S.card = n ^ (d - 1) ∧ ConflictFree n d S := by
  rintro n d hn ⟨p, hp, hpn, hpd⟩ ⟨S, hcard, hS⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  have hp2 := hp.two_le
  have hpn' : p ≤ n := Nat.le_of_dvd hn hpn
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hpd; omega
    · exact h
  haveI : Fact (1 < n) := ⟨by omega⟩
  -- the `2 ^ d` vectors with entries `0` and `1`
  set B : Finset (Fin d → ZMod n) :=
    univ.image (fun f : Fin d → Bool => fun i => if f i then (1 : ZMod n) else 0) with hBdef
  have hB : B.card = 2 ^ d := by
    rw [hBdef, Finset.card_image_of_injective]
    · simp
    · intro f g hfg
      funext i
      have := congrFun hfg i
      cases hf : f i <;> cases hg : g i <;> simp_all
  obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq (show p + 1 ≤ B.card by omega)
  set ys := T.toList with hys
  have hys_len : ys.length = p + 1 := by simp [ys, hTcard]
  have hys_nd : ys.Nodup := T.nodup_toList
  have hys01 : ∀ y ∈ ys, ∀ i, y i = 0 ∨ y i = 1 := by
    intro y hy i
    have hyB : y ∈ B := hTB (Finset.mem_toList.mp hy)
    rw [hBdef, Finset.mem_image] at hyB
    obtain ⟨f, -, rfl⟩ := hyB
    cases f i <;> simp
  set m := n - p with hm
  set g := gg ys m with hg
  have key : ∀ ξ : Fin d → ZMod n, ξ ≠ 0 →
      (∑ x ∈ S, ee ξ x) * (∑ z, (g z : ℂ) * ee ξ z) = 0 := by
    intro ξ hξ
    by_cases h : ∃ a ∈ ys, ∃ b ∈ ys, a ≠ b ∧ dot ξ a = dot ξ b
    · obtain ⟨a, ha, b, hb, hab, hdot⟩ := h
      apply mul_eq_zero_of_left
      obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := Function.ne_iff.mp hab
      refine shat_zero S hS hcard hd ξ hξ (a - b) ?_ k ?_ ?_
      · intro i
        rcases hys01 a ha i with h1 | h1 <;> rcases hys01 b hb i with h2 | h2 <;>
          simp [h1, h2]
      · rcases hys01 a ha k with h1 | h1 <;> rcases hys01 b hb k with h2 | h2 <;>
          simp_all
      · rw [dot_sub, hdot, sub_self]
    · apply mul_eq_zero_of_right
      rw [hg, ghat]
      push Not at h
      have hnd : (ys.map (ee ξ)).Nodup := by
        refine hys_nd.map_on (fun a ha b hb hab => ?_)
        by_contra hne
        exact h a ha b hb hne (ZMod.injective_stdAddChar hab)
      have hroot : ∀ z ∈ ys.map (ee ξ), z ^ n = 1 := by
        intro z hz
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
        simp only [ee]
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
          AddChar.map_zero_eq_one]
      exact hh_vanish' n _ (by simp [hys_len]; omega) hnd hroot m (by simp [hys_len]; omega)
  have hT1 : ∑ ξ : Fin d → ZMod n, (∑ x ∈ S, ee ξ x) * (∑ z, (g z : ℂ) * ee ξ z) =
      (n : ℂ) ^ d * ∑ x ∈ S, (g (-x) : ℂ) := by
    calc _ = ∑ ξ : Fin d → ZMod n, ∑ x ∈ S, ∑ z, (g z : ℂ) * ee ξ (x + z) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [ee_add]; ring
      _ = ∑ x ∈ S, ∑ z, (g z : ℂ) * ∑ ξ : Fin d → ZMod n, ee ξ (x + z) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ x ∈ S, (g (-x) : ℂ) * (n : ℂ) ^ d := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [sum_ee]
            rw [Finset.sum_eq_single (-x)]
            · simp
            · intro z _ hz
              rw [if_neg, mul_zero]
              intro h
              apply hz
              linear_combination h
            · simp
      _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
  have hT2 : ∑ ξ : Fin d → ZMod n, (∑ x ∈ S, ee ξ x) * (∑ z, (g z : ℂ) * ee ξ z) =
      (S.card : ℂ) * (n.choose p : ℂ) := by
    rw [Finset.sum_eq_single 0 (fun ξ _ hξ => key ξ hξ) (by simp)]
    simp only [ee_zero_left, mul_one, sum_const, nsmul_eq_mul]
    congr 1
    have := gg_card ys m
    rw [hys_len, show m + (p + 1) - 1 = n by omega, hm, Nat.choose_symm hpn'] at this
    rw [hg]
    exact_mod_cast this
  have hnat : n ^ d * ∑ x ∈ S, g (-x) = n ^ (d - 1) * n.choose p := by
    have h := hT1.symm.trans hT2
    rw [hcard] at h
    exact_mod_cast h
  have hfin : n * ∑ x ∈ S, g (-x) = n.choose p := by
    have hpos : 0 < n ^ (d - 1) := pow_pos hn _
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [← hnat, ← mul_assoc, ← pow_succ]
    congr 2
    omega
  exact not_dvd_choose hp hpn hn ⟨_, hfin.symm⟩

end OMAQueens

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_18237.main := OMAQueens.queens
