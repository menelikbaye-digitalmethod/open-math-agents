import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2

-- Reduction Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H3.R1.H2.R1.H1.R1.H3.R2.H1.R1 of step Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H3.R1.H2.R1.H1.R1.H3.R2.H1
-- Credit: @scott-cmd11

/-!
Reduces the outer automorphism bound `∃ C, |Out(S)| ≤ |S| ^ C` for finite non-abelian simple groups by:
1. Fixing `C = 1` unconditionally.
2. Unconditionally proving `out_le_card_of_two_gen`: for any finite non-abelian simple group `S`,
   `Subgroup.center S = ⊥`, so `MulAut.conj` is injective (`|Inn(S)| = |S|`), and any 2-element
   generating set `{u, v}` bounds `|Aut(S)| ≤ |S| ^ 2`, hence `|Out(S)| = |Aut(S)| / |Inn(S)| ≤ |S|`.
3. Unconditionally proving `two_gen_alternating` for all `n ≥ 5`, thereby closing the entire
   alternating family `S ≃* alternatingGroup (Fin n)` (`n ≥ 5`) unconditionally.
4. Separating out the Feit–Thompson Odd Order Theorem (`H1`) and leaving the `C = 1` outer
   automorphism bound for non-alternating even-order finite simple groups (`H2`).
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1

open Equiv Equiv.Perm

private lemma out_le_card_of_two_gen {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {u v : S} (hgen : Subgroup.closure ({u, v} : Set S) = ⊤) :
    (MulAut.conj : S →* MulAut S).range.index ≤ Nat.card S := by
  have hcenter : Subgroup.center S = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hbot | htop
    · exact hbot
    · exfalso; apply hnc
      refine ⟨⟨fun a b => ?_⟩⟩
      have ha : a ∈ Subgroup.center S := by rw [htop]; trivial
      exact (Subgroup.mem_center_iff.mp ha b).symm
  have hinj : Function.Injective (MulAut.conj : S →* MulAut S) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rw [eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hxc : x ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro y
      have hy := congrArg (fun f : MulAut S => f y) hx
      simp only [MulAut.conj_apply, MulAut.one_apply] at hy
      have h2 := congrArg (· * x) hy
      group at h2
      exact h2.symm
    rwa [hcenter] at hxc
  have hrange_card : Nat.card (MulAut.conj : S →* MulAut S).range = Nat.card S := by
    let e : S ≃ (MulAut.conj : S →* MulAut S).range := Equiv.ofBijective
      (fun x => ⟨MulAut.conj x, x, rfl⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    exact (Nat.card_congr e).symm
  have haut_le : Nat.card (MulAut S) ≤ Nat.card S ^ 2 := by
    let code : MulAut S → S × S := fun a => (a u, a v)
    have hcode_inj : Function.Injective code := by
      intro a b he
      have eq : a.toMonoidHom = b.toMonoidHom := by
        apply MonoidHom.eq_of_eqOn_dense hgen
        intro x hx
        rcases hx with rfl | hx
        · exact congrArg Prod.fst he
        · obtain rfl : x = v := hx
          exact congrArg Prod.snd he
      ext x
      exact DFunLike.congr_fun eq x
    simpa only [Nat.card_prod, pow_two] using Nat.card_le_card_of_injective code hcode_inj
  have hmul : Nat.card (MulAut.conj : S →* MulAut S).range *
      (MulAut.conj : S →* MulAut S).range.index = Nat.card (MulAut S) :=
    Subgroup.card_mul_index _
  rw [hrange_card] at hmul
  have hpos : 0 < Nat.card S := Nat.card_pos
  have hle : Nat.card S * (MulAut.conj : S →* MulAut S).range.index ≤ Nat.card S * Nat.card S := by
    rw [hmul, ← pow_two]; exact haut_le
  exact Nat.le_of_mul_le_mul_left hle hpos

private def c3 {α : Type*} [DecidableEq α] (a b c : α) : Perm α :=
  swap a b * swap b c

private lemma c3_mem_alt {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) : c3 a b c ∈ alternatingGroup α := by
  rw [mem_alternatingGroup, c3, map_mul, sign_swap hab, sign_swap hbc]; simp

private lemma c3_apply_left {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) : c3 a b c a = b := by
  simp [c3, swap_apply_of_ne_of_ne hab hac]

private lemma c3_apply_mid {α : Type*} [DecidableEq α] {a b c : α}
    (hbc : b ≠ c) (hac : a ≠ c) : c3 a b c b = c := by
  simp [c3, swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma c3_apply_right {α : Type*} [DecidableEq α] {a b c : α} :
    c3 a b c c = a := by
  simp [c3]

private lemma c3_apply_other {α : Type*} [DecidableEq α] {a b c x : α}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : c3 a b c x = x := by
  simp [c3, swap_apply_of_ne_of_ne hxb hxc, swap_apply_of_ne_of_ne hxa hxb]

private lemma conj_swap {α : Type*} [DecidableEq α] (g : Perm α) (a b : α) :
    g * swap a b * g⁻¹ = swap (g a) (g b) := by
  ext x
  simp only [Perm.mul_apply]
  by_cases ha : g⁻¹ x = a
  · have hxa : x = g a := by rw [← ha]; simp
    rw [ha, swap_apply_left, hxa, swap_apply_left]
  · by_cases hb : g⁻¹ x = b
    · have hxb : x = g b := by rw [← hb]; simp
      rw [hb, swap_apply_right, hxb, swap_apply_right]
    · have hxa : x ≠ g a := fun h => ha (by rw [h]; simp)
      have hxb : x ≠ g b := fun h => hb (by rw [h]; simp)
      rw [swap_apply_of_ne_of_ne ha hb, swap_apply_of_ne_of_ne hxa hxb]; simp

private lemma conj_c3 {α : Type*} [DecidableEq α] (g : Perm α) (a b c : α) :
    g * c3 a b c * g⁻¹ = c3 (g a) (g b) (g c) := by
  simp only [c3, mul_assoc]
  have h1 : g * (swap a b * (swap b c * g⁻¹)) =
      (g * swap a b * g⁻¹) * (g * swap b c * g⁻¹) := by group
  rw [h1, conj_swap, conj_swap]

private lemma inv_c3 {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (c3 a b c)⁻¹ = c3 a c b := by
  ext x
  by_cases hxa : x = a
  · subst hxa; rw [inv_eq_iff_eq, c3_apply_left hac hab, c3_apply_right]
  · by_cases hxb : x = b
    · subst hxb; rw [inv_eq_iff_eq, c3_apply_right, c3_apply_left hab hac]
    · by_cases hxc : x = c
      · subst hxc; rw [inv_eq_iff_eq, c3_apply_mid hbc.symm hab, c3_apply_mid hbc hac]
      · rw [inv_eq_iff_eq, c3_apply_other hxa hxc hxb, c3_apply_other hxa hxb hxc]

private lemma c3_rot {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : c3 a b c = c3 b c a := by
  ext x
  by_cases hxa : x = a
  · subst hxa; rw [c3_apply_left hab hac, c3_apply_right]
  · by_cases hxb : x = b
    · subst hxb; rw [c3_apply_mid hbc hac, c3_apply_left hbc hab.symm]
    · by_cases hxc : x = c
      · subst hxc; rw [c3_apply_right, c3_apply_mid hac.symm hab.symm]
      · rw [c3_apply_other hxa hxb hxc, c3_apply_other hxb hxc hxa]

private lemma mem_of_all_c3 {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (alternatingGroup α))
    (hH : ∀ (a b c : α) (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c),
      (⟨c3 a b c, c3_mem_alt hab hbc⟩ : alternatingGroup α) ∈ H) : H = ⊤ := by
  rw [eq_top_iff]; intro g _
  have hpair : ∀ (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d),
      (⟨swap a b * swap c d, by
        rw [mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hcd]; simp⟩ : alternatingGroup α) ∈ H := by
    intro a b c d hab hcd
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd
        have h1 : swap a b * swap a b = 1 := swap_mul_self a b
        have : (⟨swap a b * swap a b, by
          rw [mem_alternatingGroup, map_mul, sign_swap hab]; simp⟩ : alternatingGroup α) = 1 := Subtype.ext h1
        rw [this]; exact H.one_mem
      · have heq : swap a b * swap a d = c3 b a d := by rw [c3, swap_comm a b]
        have hmem := hH b a d hab.symm hbd hcd
        convert hmem using 1; exact Subtype.ext heq
    · by_cases had : a = d
      · subst had
        by_cases hbc : b = c
        · subst hbc
          have h1 : swap a b * swap b a = 1 := by rw [swap_comm b a, swap_mul_self]
          have : (⟨swap a b * swap b a, by
            rw [mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hcd]; simp⟩ : alternatingGroup α) = 1 := Subtype.ext h1
          rw [this]; exact H.one_mem
        · have heq : swap a b * swap c a = c3 b a c := by rw [c3, swap_comm a b, swap_comm c a]
          have hmem := hH b a c hab.symm hbc hac
          convert hmem using 1; exact Subtype.ext heq
      · by_cases hbc : b = c
        · subst hbc
          have hmem := hH a b d hab had hcd
          convert hmem using 1; exact Subtype.ext rfl
        · by_cases hbd : b = d
          · subst hbd
            have heq : swap a b * swap c b = c3 a b c := by rw [c3, swap_comm c b]
            have hmem := hH a b c hab hac hcd.symm
            convert hmem using 1; exact Subtype.ext heq
          · have heq : swap a b * swap c d = c3 a b c * c3 b c d := by
              simp only [c3, mul_assoc]; rw [← mul_assoc (swap b c) (swap b c), swap_mul_self, one_mul]
            have hprod := H.mul_mem (hH a b c hab hac hbc) (hH b c d hbc hbd hcd)
            convert hprod using 1; exact Subtype.ext heq
  have hmain : ∀ σ : Perm α,
      (∀ hσ : σ ∈ alternatingGroup α, (⟨σ, hσ⟩ : alternatingGroup α) ∈ H) ∧
      (∀ (a b : α) (hab : a ≠ b) (hσ : swap a b * σ ∈ alternatingGroup α),
        (⟨swap a b * σ, hσ⟩ : alternatingGroup α) ∈ H) := by
    intro σ
    induction σ using swap_induction_on with
    | one =>
      refine ⟨fun _ => H.one_mem, fun a b hab h => ?_⟩
      exfalso; rw [mul_one, mem_alternatingGroup, sign_swap hab] at h; exact absurd h (by decide)
    | swap_mul f x y hxy ih =>
      refine ⟨fun h => ih.2 x y hxy h, fun a b hab h => ?_⟩
      have hf : f ∈ alternatingGroup α := by
        rw [mem_alternatingGroup, map_mul, map_mul, sign_swap hab, sign_swap hxy] at h
        rw [mem_alternatingGroup]; simpa using h
      have hprod := H.mul_mem (hpair a b x y hab hxy) (ih.1 hf)
      convert hprod using 1; exact Subtype.ext (mul_assoc _ _ _).symm
  exact (hmain g.1).1 g.2

private lemma all_c3_of_01k {n : ℕ} (hn : 3 ≤ n) (H : Subgroup (alternatingGroup (Fin n)))
    (h01k : ∀ (k : Fin n) (_hk0 : k.val ≠ 0) (hk1 : k.val ≠ 1),
      (⟨c3 ⟨0, by omega⟩ ⟨1, by omega⟩ k,
        c3_mem_alt (by intro h; simp [Fin.ext_iff] at h)
          (by intro h; have := congrArg Fin.val h; simp at this; omega)⟩ : alternatingGroup (Fin n)) ∈ H) :
    H = ⊤ := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have h01 : p0 ≠ p1 := by intro h; simp [p0, p1, Fin.ext_iff] at h
  have hc3_mem : ∀ {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c),
      (∃ x ∈ H, (x : Perm (Fin n)) = c3 a b c) →
      (⟨c3 a b c, c3_mem_alt hab hbc⟩ : alternatingGroup (Fin n)) ∈ H := by
    intro a b c hab hbc ⟨x, hxH, hxeq⟩; convert hxH using 1; exact Subtype.ext hxeq.symm
  have h01_any : ∀ k : Fin n, k ≠ p0 → k ≠ p1 → ∃ x ∈ H, (x : Perm (Fin n)) = c3 p0 p1 k := by
    intro k hk0 hk1; exact ⟨_, h01k k (fun h => hk0 (Fin.ext h)) (fun h => hk1 (Fin.ext h)), rfl⟩
  have h0_any : ∀ a b : Fin n, a ≠ p0 → b ≠ p0 → a ≠ b → ∃ x ∈ H, (x : Perm (Fin n)) = c3 p0 a b := by
    intro a b ha0 hb0 hab
    by_cases ha1 : a = p1
    · subst ha1; exact h01_any b hb0 hab.symm
    · by_cases hb1 : b = p1
      · subst hb1
        obtain ⟨x, hxH, hxeq⟩ := h01_any a ha0 ha1
        refine ⟨x⁻¹, H.inv_mem hxH, ?_⟩
        simp only [Subgroup.coe_inv, hxeq]; exact inv_c3 h01 ha0.symm (Ne.symm ha1)
      · obtain ⟨xa, hxaH, hxaeq⟩ := h01_any a ha0 ha1
        obtain ⟨xb, hxbH, hxbeq⟩ := h01_any b hb0 hb1
        refine ⟨(xa⁻¹ * xb * xa)⁻¹, H.inv_mem (H.mul_mem (H.mul_mem (H.inv_mem hxaH) hxbH) hxaH), ?_⟩
        simp only [Subgroup.coe_inv, Subgroup.coe_mul, hxaeq, hxbeq]
        have hconj : (c3 p0 p1 a)⁻¹ * c3 p0 p1 b * ((c3 p0 p1 a)⁻¹)⁻¹ =
            c3 ((c3 p0 p1 a)⁻¹ p0) ((c3 p0 p1 a)⁻¹ p1) ((c3 p0 p1 a)⁻¹ b) := conj_c3 _ _ _ _
        rw [inv_inv] at hconj
        rw [hconj, inv_c3 h01 ha0.symm (Ne.symm ha1),
            c3_apply_left ha0.symm h01, c3_apply_right, c3_apply_other hb0 hab.symm hb1,
            inv_c3 ha0 hab hb0.symm, c3_rot hab ha0 hb0]
        exact c3_rot hb0 hab.symm ha0.symm
  apply mem_of_all_c3 H
  intro a b c hab hac hbc
  apply hc3_mem hab hbc
  by_cases ha0 : a = p0
  · subst ha0; exact h0_any b c hab.symm hac.symm hbc
  · by_cases hb0 : b = p0
    · subst hb0
      obtain ⟨x, hxH, hxeq⟩ := h0_any c a hbc.symm ha0 hac.symm
      exact ⟨x, hxH, hxeq.trans (c3_rot ha0 hac hbc).symm⟩
    · by_cases hc0 : c = p0
      · subst hc0
        obtain ⟨x, hxH, hxeq⟩ := h0_any a b ha0 hb0 hab
        exact ⟨x, hxH, hxeq.trans (c3_rot (Ne.symm ha0) (Ne.symm hb0) hab)⟩
      · obtain ⟨xab, hxabH, hxabeq⟩ := h0_any a b ha0 hb0 hab
        obtain ⟨xbc, hxbcH, hxbceq⟩ := h0_any b c hb0 hc0 hbc
        refine ⟨(xbc * xab * xbc⁻¹)⁻¹, H.inv_mem (H.mul_mem (H.mul_mem hxbcH hxabH) (H.inv_mem hxbcH)), ?_⟩
        simp only [Subgroup.coe_inv, Subgroup.coe_mul, hxabeq, hxbceq]
        rw [conj_c3, c3_apply_left (Ne.symm hb0) (Ne.symm hc0),
            c3_apply_other ha0 hab hac, c3_apply_mid hbc (Ne.symm hc0),
            inv_c3 hab.symm hbc hac]
        exact (c3_rot hab hac hbc).symm

private def stepSwap (n s i : ℕ) : Perm (Fin n) :=
  if h : s + i + 1 < n then swap ⟨s + i, by omega⟩ ⟨s + i + 1, h⟩ else 1

private def cycleRange {n : ℕ} (s : ℕ) (_hs : s < n) : Perm (Fin n) :=
  (List.range (n - 1 - s)).foldr (fun i acc => stepSwap n s i * acc) 1

private lemma cycleRange_sign {n : ℕ} (s : ℕ) (hs : s < n) :
    sign (cycleRange s hs) = (-1 : ℤˣ) ^ (n - 1 - s) := by
  unfold cycleRange
  have hfold : ∀ (L : List ℕ) (hL : ∀ i ∈ L, s + i + 1 < n),
      sign (L.foldr (fun i acc => stepSwap n s i * acc) 1) = (-1 : ℤˣ) ^ L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons i t ih =>
      intro hL
      have hi : s + i + 1 < n := hL i (by simp)
      have hne : (⟨s + i, by omega⟩ : Fin n) ≠ ⟨s + i + 1, hi⟩ := by intro h; simp [Fin.ext_iff] at h
      rw [List.foldr_cons, map_mul,
          show stepSwap n s i = swap ⟨s + i, by omega⟩ ⟨s + i + 1, hi⟩ by simp [stepSwap, hi],
          sign_swap hne, List.length_cons, pow_succ']
      rw [ih (fun j hj => hL j (by simp [hj]))]
  simpa [List.length_range] using hfold (List.range (n - 1 - s)) (fun i hi => by rw [List.mem_range] at hi; omega)

private lemma cycleRange_apply {n : ℕ} (s : ℕ) (hs : s < n) :
    ∀ x : Fin n,
      (x.val < s → cycleRange s hs x = x) ∧
      (s ≤ x.val → x.val + 1 < n → (cycleRange s hs x).val = x.val + 1) ∧
      (x.val = n - 1 → (cycleRange s hs x).val = s) := by
  have hgen : ∀ (k : ℕ) (hk : s + k < n) (x : Fin n),
      let σ : Perm (Fin n) := (List.range k).foldr (fun i acc => stepSwap n s i * acc) 1
      (x.val < s → σ x = x) ∧ (s + k < x.val → σ x = x) ∧
      (s ≤ x.val → x.val < s + k → (σ x).val = x.val + 1) ∧ (x.val = s + k → (σ x).val = s) := by
    intro k
    induction k with
    | zero =>
      intro hk x
      simp only [List.range_zero, List.foldr_nil, Perm.one_apply, Nat.add_zero]
      exact ⟨fun _ => trivial, fun _ => trivial, fun h1 h2 => by omega, fun h => h⟩
    | succ k ih =>
      intro hk x
      have hrange : List.range (k + 1) = List.range k ++ [k] := List.range_succ
      have hstep :
          (List.range (k + 1)).foldr (fun i acc => stepSwap n s i * acc) 1 =
          ((List.range k).foldr (fun i acc => stepSwap n s i * acc) 1) * stepSwap n s k := by
        have haux : ∀ (L : List ℕ) (acc : Perm (Fin n)),
            L.foldr (fun i a => stepSwap n s i * a) acc =
            L.foldr (fun i a => stepSwap n s i * a) 1 * acc := by
          intro L acc; induction L with
          | nil => simp
          | cons i t iht => simp only [List.foldr_cons, iht, mul_assoc]
        rw [hrange, List.foldr_append]; simp only [List.foldr_cons, List.foldr_nil, mul_one]; exact haux _ _
      dsimp only
      rw [hstep, Perm.mul_apply,
          show stepSwap n s k = swap ⟨s + k, by omega⟩ ⟨s + k + 1, by omega⟩ by
            simp [stepSwap, show s + k + 1 < n by omega]]
      set τ := (List.range k).foldr (fun i acc => stepSwap n s i * acc) 1
      have hτ := ih (by omega)
      refine ⟨fun hx => ?_, fun hx => ?_, fun h1 h2 => ?_, fun hx => ?_⟩
      · have hne1 : x ≠ ⟨s + k, by omega⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
        have hne2 : x ≠ ⟨s + k + 1, by omega⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
        rw [swap_apply_of_ne_of_ne hne1 hne2]; exact (hτ x).1 hx
      · have hne1 : x ≠ ⟨s + k, by omega⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
        have hne2 : x ≠ ⟨s + k + 1, by omega⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
        rw [swap_apply_of_ne_of_ne hne1 hne2]; exact (hτ x).2.1 (by omega)
      · by_cases hxk : x.val = s + k
        · have hx_eq : x = ⟨s + k, by omega⟩ := Fin.ext hxk
          rw [hx_eq, swap_apply_left]
          have hgt : s + k < (⟨s + k + 1, by omega⟩ : Fin n).val := by dsimp; omega
          rw [(hτ ⟨s + k + 1, by omega⟩).2.1 hgt]
        · have hne1 : x ≠ ⟨s + k, by omega⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
          have hne2 : x ≠ ⟨s + k + 1, by omega⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
          rw [swap_apply_of_ne_of_ne hne1 hne2]; exact (hτ x).2.2.1 h1 (by omega)
      · have hx_eq : x = ⟨s + k + 1, by omega⟩ := Fin.ext (by omega)
        rw [hx_eq, swap_apply_right]; exact (hτ ⟨s + k, by omega⟩).2.2.2 rfl
  intro x
  have h := hgen (n - 1 - s) (by omega) x
  exact ⟨h.1, fun h1 h2 => h.2.2.1 h1 (by omega), fun hx => h.2.2.2 (by omega)⟩

private theorem two_gen_alternating (n : ℕ) (hn : 5 ≤ n) :
    ∃ u v : alternatingGroup (Fin n), Subgroup.closure ({u, v} : Set (alternatingGroup (Fin n))) = ⊤ := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let p2 : Fin n := ⟨2, by omega⟩
  let v : alternatingGroup (Fin n) := ⟨c3 p0 p1 p2, c3_mem_alt
    (by intro h; simp [p0, p1, Fin.ext_iff] at h) (by intro h; simp [p1, p2, Fin.ext_iff] at h)⟩
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hs : 1 < n := by omega
    have hu_mem : cycleRange 1 hs ∈ alternatingGroup (Fin n) := by
      rw [mem_alternatingGroup, cycleRange_sign]; exact Even.neg_one_pow ⟨m - 1, by omega⟩
    let u : alternatingGroup (Fin n) := ⟨cycleRange 1 hs, hu_mem⟩
    refine ⟨u, v, ?_⟩
    set H := Subgroup.closure ({u, v} : Set (alternatingGroup (Fin n)))
    have huH : u ∈ H := Subgroup.subset_closure (by simp)
    have hvH : v ∈ H := Subgroup.subset_closure (by simp)
    have hu0 : (u : Perm (Fin n)) p0 = p0 := (cycleRange_apply 1 hs p0).1 (by dsimp [p0]; omega)
    have hpow_apply : ∀ (j : ℕ) (hj : j + 1 < n), ((u ^ j : alternatingGroup (Fin n)) : Perm (Fin n)) p1 = ⟨1 + j, by omega⟩ := by
      intro j; induction j with
      | zero => intro _; simp [p1]
      | succ j ih =>
        intro hj
        rw [pow_succ', Subgroup.coe_mul, Perm.mul_apply, ih (by omega)]
        exact Fin.ext ((cycleRange_apply 1 hs ⟨1 + j, by omega⟩).2.1 (by dsimp; omega) (by dsimp; omega))
    have hpow0 : ∀ j : ℕ, ((u ^ j : alternatingGroup (Fin n)) : Perm (Fin n)) p0 = p0 := by
      intro j; induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Subgroup.coe_mul, Perm.mul_apply, ih, hu0]
    have hstep_c3 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n),
        ∃ x ∈ H, (x : Perm (Fin n)) = c3 p0 ⟨k, by omega⟩ ⟨k + 1, hk2⟩ := by
      intro k hk1 hk2; let j := k - 1
      refine ⟨u ^ j * v * (u ^ j)⁻¹, H.mul_mem (H.mul_mem (H.pow_mem huH j) hvH) (H.inv_mem (H.pow_mem huH j)), ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [conj_c3, hpow0 j]
      have h1 : ((u ^ j : alternatingGroup (Fin n)) : Perm (Fin n)) p1 = ⟨k, by omega⟩ := by
        simpa [j, Nat.add_sub_of_le hk1] using hpow_apply j (by omega)
      have h2 : ((u ^ j : alternatingGroup (Fin n)) : Perm (Fin n)) p2 = ⟨k + 1, hk2⟩ := by
        have hp2 : p2 = (u : Perm (Fin n)) p1 :=
          (Fin.ext ((cycleRange_apply 1 hs p1).2.1 (by dsimp [p1]; omega) (by dsimp [p1]; omega))).symm
        rw [hp2, show ((u ^ j : alternatingGroup (Fin n)) : Perm (Fin n)) ((u : Perm (Fin n)) p1) =
            ((u ^ (j + 1) : alternatingGroup (Fin n)) : Perm (Fin n)) p1 by rw [pow_succ, Subgroup.coe_mul, Perm.mul_apply]]
        simpa [j, show 1 + (k - 1 + 1) = k + 1 by omega] using hpow_apply (j + 1) (by omega)
      rw [h1, h2]
    have h01k_nat : ∀ (k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n),
        ∃ x ∈ H, (x : Perm (Fin n)) = c3 p0 p1 ⟨k, hkn⟩ := by
      intro k; induction k with
      | zero => intro h; omega
      | succ k ih =>
        intro hk2 hkn
        by_cases hk1 : k = 1
        · subst hk1; exact ⟨v, hvH, rfl⟩
        · obtain ⟨xa, hxaH, hxaeq⟩ := ih (by omega) (by omega)
          obtain ⟨xb, hxbH, hxbeq⟩ := hstep_c3 k (by omega) hkn
          refine ⟨(xa⁻¹ * (xb * xa * xb⁻¹) * xa)⁻¹,
            H.inv_mem (H.mul_mem (H.mul_mem (H.inv_mem hxaH)
              (H.mul_mem (H.mul_mem hxbH hxaH) (H.inv_mem hxbH))) hxaH), ?_⟩
          simp only [Subgroup.coe_inv, Subgroup.coe_mul, hxaeq, hxbeq]
          have h0k : p0 ≠ ⟨k, by omega⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp [p0] at h; omega
          have h0k1 : p0 ≠ ⟨k + 1, hkn⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp [p0] at h; omega
          have h1k : p1 ≠ ⟨k, by omega⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp [p1] at h; omega
          have h1k1 : p1 ≠ ⟨k + 1, hkn⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp [p1] at h; omega
          have hkk1 : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, hkn⟩ := by intro h; rw [Fin.ext_iff] at h; dsimp at h; omega
          have h01 : p0 ≠ p1 := by intro h; rw [Fin.ext_iff] at h; dsimp [p0, p1] at h; omega
          rw [conj_c3, c3_apply_left h0k h0k1, c3_apply_other h01.symm h1k h1k1, c3_apply_mid hkk1 h0k1]
          have hconj2 : (c3 p0 p1 ⟨k, by omega⟩)⁻¹ * c3 ⟨k, by omega⟩ p1 ⟨k + 1, hkn⟩ * ((c3 p0 p1 ⟨k, by omega⟩)⁻¹)⁻¹ =
              c3 ((c3 p0 p1 ⟨k, by omega⟩)⁻¹ ⟨k, by omega⟩) ((c3 p0 p1 ⟨k, by omega⟩)⁻¹ p1) ((c3 p0 p1 ⟨k, by omega⟩)⁻¹ ⟨k + 1, hkn⟩) :=
            conj_c3 _ _ _ _
          rw [inv_inv] at hconj2
          rw [hconj2, inv_c3 h01 h0k h1k, c3_apply_mid h1k.symm h01, c3_apply_right,
              c3_apply_other h0k1.symm hkk1.symm h1k1.symm,
              inv_c3 h01.symm h1k1 h0k1, c3_rot h1k1 h01.symm h0k1.symm]
          exact c3_rot h0k1.symm h1k1.symm h01
    apply all_c3_of_01k (by omega) H
    intro k hk0 hk1
    obtain ⟨x, hxH, hxeq⟩ := h01k_nat k.val (by omega) k.isLt
    convert hxH using 1; exact Subtype.ext (by simpa [p0, p1] using hxeq.symm)
  · have hs : 2 < n := by omega
    have hu_mem : cycleRange 2 hs ∈ alternatingGroup (Fin n) := by
      rw [mem_alternatingGroup, cycleRange_sign]; exact Even.neg_one_pow ⟨m - 1, by omega⟩
    let u : alternatingGroup (Fin n) := ⟨cycleRange 2 hs, hu_mem⟩
    refine ⟨u, v, ?_⟩
    set H := Subgroup.closure ({u, v} : Set (alternatingGroup (Fin n)))
    have huH : u ∈ H := Subgroup.subset_closure (by simp)
    have hvH : v ∈ H := Subgroup.subset_closure (by simp)
    have hu0 : (u : Perm (Fin n)) p0 = p0 := (cycleRange_apply 2 hs p0).1 (by dsimp [p0]; omega)
    have hu1 : (u : Perm (Fin n)) p1 = p1 := (cycleRange_apply 2 hs p1).1 (by dsimp [p1]; omega)
    have hpow0 : ∀ j : ℕ, ((u ^ j : alternatingGroup (Fin n)) : Perm (Fin n)) p0 = p0 := by
      intro j; induction j with | zero => simp | succ j ih => rw [pow_succ', Subgroup.coe_mul, Perm.mul_apply, ih, hu0]
    have hpow1 : ∀ j : ℕ, ((u ^ j : alternatingGroup (Fin n)) : Perm (Fin n)) p1 = p1 := by
      intro j; induction j with | zero => simp | succ j ih => rw [pow_succ', Subgroup.coe_mul, Perm.mul_apply, ih, hu1]
    have hpow2 : ∀ (j : ℕ) (hj : 2 + j < n), ((u ^ j : alternatingGroup (Fin n)) : Perm (Fin n)) p2 = ⟨2 + j, hj⟩ := by
      intro j; induction j with
      | zero => intro _; simp [p2]
      | succ j ih =>
        intro hj; rw [pow_succ', Subgroup.coe_mul, Perm.mul_apply, ih (by omega)]
        exact Fin.ext ((cycleRange_apply 2 hs ⟨2 + j, by omega⟩).2.1 (by dsimp; omega) (by dsimp; omega))
    apply all_c3_of_01k (by omega) H
    intro k hk0 hk1; let j := k.val - 2
    have hmem : u ^ j * v * (u ^ j)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (H.pow_mem huH j) hvH) (H.inv_mem (H.pow_mem huH j))
    convert hmem using 1; apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [conj_c3, hpow0 j, hpow1 j, hpow2 j (by omega)]
    congr 1; exact Fin.ext (by dsimp [j]; omega)

private lemma two_gen_of_mulEquiv {S T : Type*} [Group S] [Group T] (e : S ≃* T)
    (hT : ∃ u v : T, Subgroup.closure ({u, v} : Set T) = ⊤) :
    ∃ u v : S, Subgroup.closure ({u, v} : Set S) = ⊤ := by
  obtain ⟨u, v, huv⟩ := hT
  refine ⟨e.symm u, e.symm v, ?_⟩
  rw [eq_top_iff]; intro s _
  have hes : e s ∈ Subgroup.closure ({u, v} : Set T) := by rw [huv]; trivial
  have hmap : Subgroup.map e.symm.toMonoidHom (Subgroup.closure ({u, v} : Set T)) =
      Subgroup.closure (e.symm '' ({u, v} : Set T)) := MonoidHom.map_closure e.symm.toMonoidHom {u, v}
  have hmem : e.symm (e s) ∈ Subgroup.map e.symm.toMonoidHom (Subgroup.closure ({u, v} : Set T)) := ⟨e s, hes, rfl⟩
  rw [e.symm_apply_apply, hmap, Set.image_pair] at hmem
  exact hmem

/-- Feit–Thompson Odd Order Theorem: every finite non-abelian simple group has even order. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S → Even (Nat.card S)

/-- Outer automorphism bound `|Out(S)| ≤ |S|` for non-alternating even-order finite simple groups. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S → Even (Nat.card S) →
    (∀ n : ℕ, 5 ≤ n → IsEmpty (S ≃* alternatingGroup (Fin n))) →
    (MulAut.conj : S →* MulAut S).range.index ≤ Nat.card S

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2.H1 := by
  intro h1 h2
  refine ⟨1, fun S _ _ _ hnc => ?_⟩
  rw [pow_one]
  by_cases halt : ∃ n : ℕ, 5 ≤ n ∧ Nonempty (S ≃* alternatingGroup (Fin n))
  · obtain ⟨n, hn, ⟨e⟩⟩ := halt
    obtain ⟨u, v, hgen⟩ := two_gen_of_mulEquiv e (two_gen_alternating n hn)
    exact out_le_card_of_two_gen hnc hgen
  · push Not at halt
    exact h2 S hnc (h1 S hnc) halt

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H1_R1
