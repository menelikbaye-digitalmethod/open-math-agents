import OMAStatements.S_mo_337227

namespace Mo337227

open Finset

/-- Predicate stating that `A : Finset (ZMod d)` contains `0, a, b` with all cyclic gaps `< d / 2`. -/
def HasThreeGoodGaps (d : ℕ) (A : Finset (ZMod d)) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ b < d ∧ 2 * a < d ∧ 2 * (b - a) < d ∧ 2 * (d - b) < d ∧
    (0 : ZMod d) ∈ A ∧ (a : ZMod d) ∈ A ∧ (b : ZMod d) ∈ A

/-- Predicate stating that `A : Finset (ZMod d)` contains `0, a, b, c` with all cyclic gaps `< d / 2`. -/
def HasFourGoodGaps (d : ℕ) (A : Finset (ZMod d)) : Prop :=
  ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ c < d ∧
    2 * a < d ∧ 2 * (b - a) < d ∧ 2 * (c - b) < d ∧ 2 * (d - c) < d ∧
    (0 : ZMod d) ∈ A ∧ (a : ZMod d) ∈ A ∧ (b : ZMod d) ∈ A ∧ (c : ZMod d) ∈ A

/-- Covering condition: every translate of `A` meets `{z : ZMod d | z.val < (d - 1) / 2}`. -/
def CoversHalf (d : ℕ) (A : Finset (ZMod d)) : Prop :=
  ∀ z : ZMod d, ∃ y ∈ A, (z + y).val < (d - 1) / 2

private lemma val_neg_cast_add {d : ℕ} [NeZero d] {c y : ℕ} (hcy : c ≤ y) (hyd : y < d) :
    ((-(c : ZMod d)) + (y : ZMod d)).val = y - c := by
  have h1 : (-(c : ZMod d)) + (y : ZMod d) = ((y - c : ℕ) : ZMod d) := by
    rw [Nat.cast_sub hcy]
    ring
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma val_neg_cast_zero {d : ℕ} [NeZero d] {c : ℕ} (hcd : c < d) (hcpos : 0 < c) :
    ((-(c : ZMod d)) + (0 : ZMod d)).val = d - c := by
  have h1 : (-(c : ZMod d)) + (0 : ZMod d) = ((d - c : ℕ) : ZMod d) := by
    rw [add_zero, Nat.cast_sub (le_of_lt hcd), ZMod.natCast_self, zero_sub]
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma coversHalf_of_fourGoodGaps {d : ℕ} [NeZero d] {A : Finset (ZMod d)}
    (h : HasFourGoodGaps d A) : CoversHalf d A := by
  rcases h with ⟨a, b, c0, hab, hbc, hcd, h2a, h2ba, h2cb, h2dc, h0, ha, hb, hc0⟩
  have hd3 : 3 ≤ d := by omega
  intro z
  set k := (-z).val
  have hk : k < d := ZMod.val_lt (-z)
  have hz_eq : z = -(k : ZMod d) := by simp [k]
  rw [hz_eq]
  rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hkpos
  · rw [← hk0]
    refine ⟨0, h0, ?_⟩
    simp only [Nat.cast_zero, neg_zero, add_zero, ZMod.val_zero]
    omega
  · by_cases hka : k ≤ a
    · refine ⟨a, ha, ?_⟩
      rw [val_neg_cast_add hka (by omega)]
      omega
    · by_cases hkb : k ≤ b
      · refine ⟨b, hb, ?_⟩
        rw [val_neg_cast_add hkb (by omega)]
        omega
      · by_cases hkc : k ≤ c0
        · refine ⟨c0, hc0, ?_⟩
          rw [val_neg_cast_add hkc hcd]
          omega
        · refine ⟨0, h0, ?_⟩
          rw [val_neg_cast_zero hk hkpos]
          omega

lemma coversHalf_of_threeGoodGaps {d : ℕ} [NeZero d] {A : Finset (ZMod d)}
    (h : HasThreeGoodGaps d A) : CoversHalf d A := by
  rcases h with ⟨a, b, hab, hbd, h2a, h2ba, h2db, h0, ha, hb⟩
  exact coversHalf_of_fourGoodGaps ⟨a, b, b, hab, le_rfl, hbd, h2a, h2ba, by omega, h2db, h0, ha, hb, hb⟩

lemma coversHalf_neg {d : ℕ} [NeZero d] {A : Finset (ZMod d)}
    (h : CoversHalf d A) : ∀ z : ZMod d, ∃ y ∈ A, (z - y).val < (d - 1) / 2 := by
  by_cases hd1 : d = 1
  · subst hd1
    intro z
    rcases h 0 with ⟨y, hy, hy0⟩
    omega
  by_cases hd2 : d = 2
  · subst hd2
    intro z
    rcases h 0 with ⟨y, hy, hy0⟩
    omega
  have hd3 : 3 ≤ d := by
    have := Nat.pos_of_ne_zero (NeZero.ne d)
    omega
  set m := (d - 1) / 2
  have hm_pos : 0 < m := by omega
  have hm_lt : m < d := by omega
  intro z
  rcases h (((m - 1 : ℕ) : ZMod d) - z) with ⟨y, hyA, hy⟩
  refine ⟨y, hyA, ?_⟩
  have heq : (((m - 1 : ℕ) : ZMod d) - z) + y = ((m - 1 : ℕ) : ZMod d) - (z - y) := by ring
  rw [heq] at hy
  set w := z - y
  have hw_lt : w.val < d := ZMod.val_lt w
  by_cases hw_lt_m : w.val < m
  · exact hw_lt_m
  · exfalso
    have hsub : ((m - 1 : ℕ) : ZMod d) - w = ((d + (m - 1) - w.val : ℕ) : ZMod d) := by
      symm
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
        Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
    rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hy
    omega

lemma stab_of_coversHalf {n c d u : ℕ} (hn : n = c * d) (hc : 0 < c) (hd : 0 < d)
    (hu : Nat.Coprime u d) {S : Finset (ZMod n)}
    (hcov : CoversHalf d (S.image (fun s : ZMod n => ((u * s.val : ℕ) : ZMod d)))) :
    ∃ X : Finset (ZMod n), 2 * X.card < n ∧
      ∀ a : ZMod n, (∃ s ∈ S, a + s ∈ X) ∧ (∃ s ∈ S, a - s ∈ X) := by
  subst hn
  have : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have : NeZero (c * d) := ⟨Nat.ne_of_gt (Nat.mul_pos hc hd)⟩
  set m := (d - 1) / 2
  set X : Finset (ZMod (c * d)) :=
    Finset.univ.filter (fun x : ZMod (c * d) => ((u * x.val : ℕ) : ZMod d).val < m)
  refine ⟨X, ?_, ?_⟩
  · have := card_le_card_of_injOn (fun x : ZMod (c * d) => (x.val / d, u * x.val % d))
      (s := X) (t := range c ×ˢ range m) (fun x hx => ?_) (fun x _ y _ h => ?_)
    · rw [card_product, card_range, card_range] at this
      nlinarith [Nat.mul_lt_mul_of_pos_left (show 2 * m < d by omega) hc]
    · simp only [X, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, ZMod.val_natCast] at hx
      simp [Nat.div_lt_iff_lt_mul hd, hx, ZMod.val_lt x]
    · simp only [Prod.mk.injEq] at h
      exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val d, ← Nat.div_add_mod y.val d, h.1,
        Nat.ModEq.cancel_left_of_coprime hu.symm h.2])
  · intro a
    have hproj_add : ∀ s : ZMod (c * d),
        ((u * (a + s).val : ℕ) : ZMod d) = ((u * a.val : ℕ) : ZMod d) + ((u * s.val : ℕ) : ZMod d) := by
      intro s
      have hcast : ((a + s).val : ZMod d) = (a.val : ZMod d) + (s.val : ZMod d) := by
        have h1 : (a + s).val ≡ a.val + s.val [MOD c * d] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simp
        have h2 : (a + s).val ≡ a.val + s.val [MOD d] := h1.of_dvd (dvd_mul_left d c)
        rw [← ZMod.natCast_eq_natCast_iff] at h2
        simpa using h2
      push_cast
      rw [hcast]
      ring
    have hproj_sub : ∀ s : ZMod (c * d),
        ((u * (a - s).val : ℕ) : ZMod d) = ((u * a.val : ℕ) : ZMod d) - ((u * s.val : ℕ) : ZMod d) := by
      intro s
      have hcast : ((a - s).val : ZMod d) = (a.val : ZMod d) - (s.val : ZMod d) := by
        have h1 : (a - s).val + s.val ≡ a.val [MOD c * d] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          push_cast
          simp
        have h2 : (a - s).val + s.val ≡ a.val [MOD d] := h1.of_dvd (dvd_mul_left d c)
        rw [← ZMod.natCast_eq_natCast_iff] at h2
        push_cast at h2
        exact eq_sub_of_add_eq h2
      push_cast
      rw [hcast]
      ring
    constructor
    · rcases hcov ((u * a.val : ℕ) : ZMod d) with ⟨y, hy, hyval⟩
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hproj_add s]
    · rcases coversHalf_neg hcov ((u * a.val : ℕ) : ZMod d) with ⟨y, hy, hyval⟩
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hproj_sub s]

lemma hasThreeGoodGaps_insert_shift {m : ℕ} [NeZero m] {a b : ℕ} {r : ZMod m} {B : Finset (ZMod m)}
    (hsub : ∀ z : ZMod m, z ∈ ({0, (a : ZMod m), (b : ZMod m)} : Finset (ZMod m)) → z + r ∈ B)
    (h0B : (0 : ZMod m) ∈ B)
    (h0r : r = 0 ∨ r = -(a : ZMod m) ∨ r = -(b : ZMod m))
    (hab : a ≤ b) (hbm : b < m) (h2a : 2 * a < m) (h2ba : 2 * (b - a) < m) (h2mb : 2 * (m - b) < m) :
    HasThreeGoodGaps m B := by
  have hmem0 : (0 : ZMod m) + r ∈ B := hsub 0 (by simp)
  have hmema : (a : ZMod m) + r ∈ B := hsub a (by simp)
  have hmemb : (b : ZMod m) + r ∈ B := hsub b (by simp)
  rcases h0r with rfl | rfl | rfl
  · refine ⟨a, b, hab, hbm, h2a, h2ba, h2mb, h0B, ?_, ?_⟩
    · simpa using hmema
    · simpa using hmemb
  · refine ⟨b - a, m - a, by omega, by omega, h2ba, by omega, by omega, h0B, ?_, ?_⟩
    · rw [Nat.cast_sub hab]
      convert hmemb using 1
      ring
    · rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      simpa using hmem0
  · refine ⟨m - b, m - b + a, by omega, by omega, h2mb, by omega, by omega, h0B, ?_, ?_⟩
    · rw [Nat.cast_sub (le_of_lt hbm), ZMod.natCast_self, zero_sub]
      simpa using hmem0
    · rw [Nat.cast_add, Nat.cast_sub (le_of_lt hbm), ZMod.natCast_self, zero_sub]
      convert hmema using 1
      ring

lemma stab_shift {n : ℕ} [NeZero n] {S : Finset (ZMod n)} (s0 : ZMod n)
    (h : ∃ X : Finset (ZMod n), 2 * X.card < n ∧
      ∀ a : ZMod n, (∃ s ∈ S.image (· - s0), a + s ∈ X) ∧ (∃ s ∈ S.image (· - s0), a - s ∈ X)) :
    ∃ X : Finset (ZMod n), 2 * X.card < n ∧
      ∀ a : ZMod n, (∃ s ∈ S, a + s ∈ X) ∧ (∃ s ∈ S, a - s ∈ X) := by
  rcases h with ⟨X, hcard, hstab⟩
  refine ⟨X, hcard, fun a => ?_⟩
  constructor
  · rcases (hstab (a + s0)).1 with ⟨s', hs', hmem⟩
    rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    convert hmem using 1
    ring
  · rcases (hstab (a - s0)).2 with ⟨s', hs', hmem⟩
    rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    convert hmem using 1
    ring

lemma reduce_gcd {n : ℕ} (hn : 0 < n) {S : Finset (ZMod n)} (hS4 : S.card = 4) (h0 : (0 : ZMod n) ∈ S)
    (hred : ∀ (n' : ℕ) (hn' : 0 < n') (S' : Finset (ZMod n')),
      S'.card = 4 → (0 : ZMod n') ∈ S' → Nat.gcd n' (S'.gcd ZMod.val) = 1 →
      ∃ X' : Finset (ZMod n'), 2 * X'.card < n' ∧
        ∀ a : ZMod n', (∃ s ∈ S', a + s ∈ X') ∧ (∃ s ∈ S', a - s ∈ X')) :
    ∃ X : Finset (ZMod n), 2 * X.card < n ∧
      ∀ a : ZMod n, (∃ s ∈ S, a + s ∈ X) ∧ (∃ s ∈ S, a - s ∈ X) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  set g := Nat.gcd n (S.gcd ZMod.val)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (fun h => by
    have : n = 0 := Nat.eq_zero_of_gcd_eq_zero_left h
    omega)
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n _
  have hg_dvd_s : ∀ s ∈ S, g ∣ s.val := fun s hs =>
    dvd_trans (Nat.gcd_dvd_right n _) (Finset.gcd_dvd hs)
  set n' := n / g
  have hn'g : n = n' * g := (Nat.div_mul_cancel hg_dvd_n).symm
  have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn hg_dvd_n) hg_pos
  have : NeZero n' := ⟨Nat.ne_of_gt hn'_pos⟩
  let f : ZMod n → ZMod n' := fun s => ((s.val / g : ℕ) : ZMod n')
  set S' := S.image f
  have hfinj : Set.InjOn f S := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 : s₁.val / g < n' := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn'g]; exact ZMod.val_lt s₁)
    have h2 : s₂.val / g < n' := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn'g]; exact ZMod.val_lt s₂)
    have hval := congrArg ZMod.val heq
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    have hs1_eq : (s₁.val / g) * g = s₁.val := Nat.div_mul_cancel (hg_dvd_s s₁ hs₁)
    have hs2_eq : (s₂.val / g) * g = s₂.val := Nat.div_mul_cancel (hg_dvd_s s₂ hs₂)
    exact ZMod.val_injective n (by rw [← hs1_eq, ← hs2_eq, hval])
  have hS'4 : S'.card = 4 := by
    rw [Finset.card_image_of_injOn hfinj, hS4]
  have h0' : (0 : ZMod n') ∈ S' := by
    refine Finset.mem_image.mpr ⟨0, h0, ?_⟩
    simp [f]
  have hgcd' : Nat.gcd n' (S'.gcd ZMod.val) = 1 := by
    set d := Nat.gcd n' (S'.gcd ZMod.val)
    have hd_n' : d ∣ n' := Nat.gcd_dvd_left _ _
    have hd_s' : ∀ s' ∈ S', d ∣ s'.val := fun s' hs' =>
      dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hs')
    have hgd_n : d * g ∣ n := by rw [hn'g]; exact Nat.mul_dvd_mul_right hd_n' g
    have hgd_s : d * g ∣ S.gcd ZMod.val := by
      refine Finset.dvd_gcd fun s hs => ?_
      have hdiv : d ∣ (f s).val := hd_s' (f s) (Finset.mem_image_of_mem f hs)
      have hlt : s.val / g < n' := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn'g]; exact ZMod.val_lt s)
      simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hdiv
      have hs_eq : (s.val / g) * g = s.val := Nat.div_mul_cancel (hg_dvd_s s hs)
      rw [← hs_eq]
      exact Nat.mul_dvd_mul_right hdiv g
    have hgd_g : d * g ∣ g := Nat.dvd_gcd hgd_n hgd_s
    have hd_dvd_1 : d ∣ 1 := by
      have : d * g ∣ 1 * g := by simpa using hgd_g
      exact (Nat.mul_dvd_mul_iff_right hg_pos).mp this
    exact Nat.dvd_one.mp hd_dvd_1
  rcases hred n' hn'_pos S' hS'4 h0' hgcd' with ⟨X', hX'card, hX'stab⟩
  set X : Finset (ZMod n) := Finset.univ.filter (fun x : ZMod n => f x ∈ X')
  refine ⟨X, ?_, ?_⟩
  · have := card_le_card_of_injOn (fun x : ZMod n => (x.val / g, x.val % g)) (s := X)
      (t := X'.image ZMod.val ×ˢ range g) (fun x hx => ?_) (fun x _ y _ h => ?_)
    · rw [card_product, card_range] at this
      nlinarith [card_image_le (s := X') (f := ZMod.val)]
    · have hlt : x.val / g < n' := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hn'g]; exact ZMod.val_lt x)
      simp only [X, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [mem_coe, mem_product, mem_range, Nat.mod_lt _ hg_pos, and_true, mem_image]
      exact ⟨_, hx, by simp [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]⟩
    · simp only [Prod.mk.injEq] at h
      exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val g, ← Nat.div_add_mod y.val g, h.1, h.2])
  · intro a
    have hdiv_mod_helper : ∀ Q r : ℕ, r < g → (Q * g + r) % n / g = Q % n' := by
      intro Q r hr
      have hQ : Q * g + r = (Q / n') * n + (Q % n' * g + r) := by
        rw [hn'g]
        have hdm := Nat.div_add_mod' Q n'
        calc Q * g + r = (Q / n' * n' + Q % n') * g + r := by rw [hdm]
          _ = Q / n' * (n' * g) + (Q % n' * g + r) := by ring
      have hrem_lt : Q % n' * g + r < n := by
        rw [hn'g]
        have hq : Q % n' < n' := Nat.mod_lt _ hn'_pos
        calc Q % n' * g + r < Q % n' * g + g := by omega
          _ = (Q % n' + 1) * g := by ring
          _ ≤ n' * g := Nat.mul_le_mul_right g hq
      have hmod : (Q * g + r) % n = Q % n' * g + r := by
        rw [hQ, Nat.mul_add_mod', Nat.mod_eq_of_lt hrem_lt]
      rw [hmod, Nat.add_div_of_dvd_right (dvd_mul_left g _), Nat.div_eq_of_lt hr,
        Nat.mul_div_cancel _ hg_pos, add_zero]
    have hadd_f : ∀ s ∈ S, f (a + s) = f a + f s := by
      intro s hs
      have hs_eq : (s.val / g) * g = s.val := Nat.div_mul_cancel (hg_dvd_s s hs)
      have ha_eq : (a.val / g) * g + a.val % g = a.val := Nat.div_add_mod' a.val g
      have hsum_mod : (a + s).val = ((a.val / g + s.val / g) * g + a.val % g) % n := by
        have h1 : (a + s).val = (a.val + s.val) % n := by
          rw [← ZMod.val_natCast (n := n) (a.val + s.val)]
          congr 1
          simp only [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [h1]
        congr 1
        linarith
      dsimp [f]
      rw [hsum_mod, hdiv_mod_helper _ _ (Nat.mod_lt _ hg_pos), ZMod.natCast_mod]
      push_cast
      rfl
    have hsub_f : ∀ s ∈ S, f (a - s) = f a - f s := by
      intro s hs
      have hs_eq : (s.val / g) * g = s.val := Nat.div_mul_cancel (hg_dvd_s s hs)
      have has_eq : ((a - s).val / g) * g + (a - s).val % g = (a - s).val := Nat.div_add_mod' _ g
      have ha_mod : a.val = (((a - s).val / g + s.val / g) * g + (a - s).val % g) % n := by
        have h0' : a.val = ((a - s).val + s.val) % n := by
          rw [← ZMod.val_natCast (n := n) ((a - s).val + s.val)]
          congr 1
          simp only [Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel]
        rw [h0']
        congr 1
        linarith
      have hfa : f a = f (a - s) + f s := by
        dsimp [f]
        rw [ha_mod, hdiv_mod_helper _ _ (Nat.mod_lt _ hg_pos), ZMod.natCast_mod]
        push_cast
        rfl
      exact eq_sub_of_add_eq hfa.symm
    constructor
    · rcases (hX'stab (f a)).1 with ⟨s', hs', hmem⟩
      rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hadd_f s hs]
    · rcases (hX'stab (f a)).2 with ⟨s', hs', hmem⟩
      rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hsub_f s hs]

/-! ### Part 3A: Hexagon pigeonhole and Q-slicing -/

private lemma sum_two_mul_sub (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, (2 * k - i) = 3 * k ^ 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range k, (2 * (k + 1) - i) =
        ∑ i ∈ Finset.range k, ((2 * k - i) + 2) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hlast : 2 * (k + 1) - k = k + 2 := by omega
    rw [hlast]
    linarith

noncomputable def hexSet (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter fun p => |p.1 - p.2| ≤ k

lemma hexSet_card (k : ℕ) : (hexSet k).card = 3 * k ^ 2 + 3 * k + 1 := by
  have hcard : (hexSet k).card =
      ∑ a ∈ Finset.Icc (-(k : ℤ)) k,
        (Finset.Icc (max (-(k : ℤ)) (a - k)) (min (k : ℤ) (a + k))).card := by
    let Ssig : Finset (Σ _a : ℤ, ℤ) := (Finset.Icc (-(k : ℤ)) k).sigma
      (fun a => Finset.Icc (max (-(k : ℤ)) (a - k)) (min (k : ℤ) (a + k)))
    have h2 : (hexSet k).card = Ssig.card := by
      refine Finset.card_bij (fun p _ => (⟨p.1, p.2⟩ : Σ _a : ℤ, ℤ)) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [hexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hab' := abs_le.mp hp.2
        simp only [Ssig, Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hp.1.1.1, hp.1.1.2⟩, max_le hp.1.2.1 (by omega), le_min hp.1.2.2 (by omega)⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · rintro ⟨a, b⟩ hp
        simp only [Ssig, Finset.mem_sigma, Finset.mem_Icc] at hp
        refine ⟨(a, b), ?_, rfl⟩
        simp only [hexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have h1 : -(k : ℤ) ≤ b := le_trans (le_max_left _ _) hp.2.1
        have h2' : a - k ≤ b := le_trans (le_max_right _ _) hp.2.1
        have h3 : b ≤ k := le_trans hp.2.2 (min_le_left _ _)
        have h4 : b ≤ a + k := le_trans hp.2.2 (min_le_right _ _)
        exact ⟨⟨hp.1, h1, h3⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
    rw [h2, Finset.card_sigma]
  rw [hcard]
  have hlen : ∀ a ∈ Finset.Icc (-(k : ℤ)) k,
      (Finset.Icc (max (-(k : ℤ)) (a - k)) (min (k : ℤ) (a + k))).card =
        2 * k + 1 - a.natAbs := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Int.card_Icc]
    have hle : max (-(k : ℤ)) (a - k) ≤ min (k : ℤ) (a + k) + 1 := by
      simp only [max_le_iff]
      omega
    omega
  rw [Finset.sum_congr rfl hlen]
  have hdecomp : Finset.Icc (-(k : ℤ)) k =
      insert (0 : ℤ) ((Finset.range k).image (fun i : ℕ => -((i : ℤ) + 1)) ∪
        (Finset.range k).image (fun i : ℕ => ((i : ℤ) + 1))) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro ha
      rcases lt_trichotomy a 0 with hneg | rfl | hpos
      · right; left
        refine ⟨(-a - 1).toNat, by omega, by omega⟩
      · left; rfl
      · right; right
        refine ⟨(a - 1).toNat, by omega, by omega⟩
    · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega
  have hdisj1 : Disjoint ((Finset.range k).image (fun i : ℕ => -((i : ℤ) + 1)))
      ((Finset.range k).image (fun i : ℕ => ((i : ℤ) + 1))) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, h⟩
    omega
  have hnot0 : (0 : ℤ) ∉ ((Finset.range k).image (fun i : ℕ => -((i : ℤ) + 1)) ∪
      (Finset.range k).image (fun i : ℕ => ((i : ℤ) + 1))) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
    constructor <;> intro i _ h <;> omega
  rw [hdecomp, Finset.sum_insert hnot0, Finset.sum_union hdisj1]
  have hinj1 : Function.Injective (fun i : ℕ => -((i : ℤ) + 1)) := by
    intro i j h; dsimp only at h; omega
  have hinj2 : Function.Injective (fun i : ℕ => ((i : ℤ) + 1)) := by
    intro i j h; dsimp only at h; omega
  rw [Finset.sum_image (fun i _ j _ h => hinj1 h), Finset.sum_image (fun i _ j _ h => hinj2 h)]
  have hs1 : ∑ x ∈ Finset.range k, (2 * k + 1 - (-((x : ℤ) + 1)).natAbs) =
      ∑ x ∈ Finset.range k, (2 * k - x) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hnat : (-((i : ℤ) + 1)).natAbs = i + 1 := by
      rw [Int.natAbs_neg]
      norm_cast
    rw [hnat]
    omega
  have hs2 : ∑ x ∈ Finset.range k, (2 * k + 1 - (((x : ℤ) + 1)).natAbs) =
      ∑ x ∈ Finset.range k, (2 * k - x) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hnat : (((i : ℤ) + 1)).natAbs = i + 1 := by norm_cast
    rw [hnat]
    omega
  rw [hs1, hs2]
  have hsum := sum_two_mul_sub k
  simp only [Int.natAbs_zero, Nat.sub_zero]
  omega

lemma exists_small_relation {m : ℕ} (hm : 4 ≤ m) (x y : ZMod m)
    (hgcd : Nat.gcd m (Nat.gcd x.val y.val) = 1) :
    ∃ k : ℕ, 2 ≤ k ∧ (k = 2 ∨ 3 * (k - 1) ^ 2 + 3 * (k - 1) + 1 ≤ m) ∧
      m < 3 * k ^ 2 + 3 * k + 1 ∧
      ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧
        |p| ≤ 2 * (k : ℤ) ∧ |q| ≤ 2 * (k : ℤ) ∧ |p + q| ≤ 2 * (k : ℤ) ∧
        (m : ℤ) ∣ p * (x.val : ℤ) + q * (y.val : ℤ) ∧
        Int.gcd (Int.gcd p q) ((p * (x.val : ℤ) + q * (y.val : ℤ)) / (m : ℤ)) = 1 := by
  have : NeZero m := ⟨by omega⟩
  have hex : ∃ k : ℕ, 2 ≤ k ∧ m < 3 * k ^ 2 + 3 * k + 1 := ⟨m + 2, by omega, by nlinarith⟩
  classical
  let k := Nat.find hex
  have hk_spec : 2 ≤ k ∧ m < 3 * k ^ 2 + 3 * k + 1 := Nat.find_spec hex
  have hk2 : 2 ≤ k := hk_spec.1
  have hkm : m < 3 * k ^ 2 + 3 * k + 1 := hk_spec.2
  have hk_min : k = 2 ∨ 3 * (k - 1) ^ 2 + 3 * (k - 1) + 1 ≤ m := by
    by_cases hk2' : k = 2
    · exact Or.inl hk2'
    · right
      have hlt : k - 1 < k := by omega
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      exact hnot (by omega)
  let S_pigeon : Finset ((ℤ × ℤ) × ZMod m) := hexSet k ×ˢ Finset.univ
  let f : (ℤ × ℤ) × ZMod m → ZMod m × ZMod m :=
    fun z => ((z.1.1 : ZMod m) - z.2 * x, (z.1.2 : ZMod m) - z.2 * y)
  have hcard : (Finset.univ : Finset (ZMod m × ZMod m)).card < S_pigeon.card := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Finset.card_product, hexSet_card,
      Finset.card_univ, ZMod.card]
    exact Nat.mul_lt_mul_of_pos_right hkm (by omega)
  have hmaps : Set.MapsTo f S_pigeon (Finset.univ : Finset (ZMod m × ZMod m)) :=
    fun _ _ => Finset.mem_univ _
  have hpig : ∃ z₁ ∈ S_pigeon, ∃ z₂ ∈ S_pigeon, z₁ ≠ z₂ ∧ f z₁ = f z₂ := by
    by_contra h
    push Not at h
    have hinj : Set.InjOn f S_pigeon := fun z₁ hz₁ z₂ hz₂ heq => by
      by_contra hne
      exact h z₁ hz₁ z₂ hz₂ hne heq
    have := Finset.card_le_card_of_injOn f hmaps hinj
    omega
  rcases hpig with ⟨⟨⟨a₁, b₁⟩, t₁⟩, hz₁, ⟨⟨a₂, b₂⟩, t₂⟩, hz₂, hne, hfeq⟩
  simp only [S_pigeon, Finset.mem_product, Finset.mem_univ, and_true, hexSet,
    Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
  set u₀ : ℤ := a₁ - a₂
  set v₀ : ℤ := b₁ - b₂
  set t : ZMod m := t₁ - t₂
  have huv_ne : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    have ha : a₁ = a₂ := by omega
    have hb : b₁ = b₂ := by omega
    have ht : t ≠ 0 := fun ht0 => hne (by
      ext <;> simp [ha, hb, sub_eq_zero.mp ht0])
    have hu_mod : (u₀ : ZMod m) = t * x := by
      have h1 := congrArg Prod.fst hfeq
      simp only [f] at h1
      push_cast [u₀, t]
      linear_combination h1
    have hv_mod : (v₀ : ZMod m) = t * y := by
      have h2 := congrArg Prod.snd hfeq
      simp only [f] at h2
      push_cast [v₀, t]
      linear_combination h2
    rw [h0.1, Int.cast_zero] at hu_mod
    rw [h0.2, Int.cast_zero] at hv_mod
    have htx : m ∣ t.val * x.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hu_mod.symm
    have hty : m ∣ t.val * y.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hv_mod.symm
    have ht_dvd : m ∣ t.val * Nat.gcd x.val y.val := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd htx hty
    have hcop : Nat.Coprime m (Nat.gcd x.val y.val) := hgcd
    have hm_dvd_t : m ∣ t.val := hcop.dvd_of_dvd_mul_right ht_dvd
    have ht_lt : t.val < m := ZMod.val_lt t
    have ht_zero : t.val = 0 := Nat.eq_zero_of_dvd_of_lt hm_dvd_t ht_lt
    exact ht (ZMod.val_injective m (by simpa using ht_zero))
  have hz₁_abs := abs_le.mp hz₁.2
  have hz₂_abs := abs_le.mp hz₂.2
  have hu_bd : |u₀| ≤ 2 * (k : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hv_bd : |v₀| ≤ 2 * (k : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have huv_bd : |u₀ - v₀| ≤ 2 * (k : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hu_mod : (u₀ : ZMod m) = t * x := by
    have h1 := congrArg Prod.fst hfeq
    simp only [f] at h1
    push_cast [u₀, t]
    linear_combination h1
  have hv_mod : (v₀ : ZMod m) = t * y := by
    have h2 := congrArg Prod.snd hfeq
    simp only [f] at h2
    push_cast [v₀, t]
    linear_combination h2
  set g₀ : ℕ := Int.gcd u₀ v₀
  have hg₀_pos : 0 < g₀ := by
    rcases huv_ne with hu0 | hv0
    · exact Int.gcd_pos_iff.mpr (Or.inl hu0)
    · exact Int.gcd_pos_iff.mpr (Or.inr hv0)
  have hg₀_u : (g₀ : ℤ) ∣ u₀ := Int.gcd_dvd_left u₀ v₀
  have hg₀_v : (g₀ : ℤ) ∣ v₀ := Int.gcd_dvd_right u₀ v₀
  set p₀ : ℤ := -v₀ / (g₀ : ℤ)
  set q₀ : ℤ := u₀ / (g₀ : ℤ)
  have hp₀_eq : (g₀ : ℤ) * p₀ = -v₀ := Int.mul_ediv_cancel' (dvd_neg.mpr hg₀_v)
  have hq₀_eq : (g₀ : ℤ) * q₀ = u₀ := Int.mul_ediv_cancel' hg₀_u
  have hp₀q₀_cop : Int.gcd p₀ q₀ = 1 := by
    have hgcd_mul : Int.gcd ((g₀ : ℤ) * p₀) ((g₀ : ℤ) * q₀) = g₀ := by
      rw [hp₀_eq, hq₀_eq, Int.gcd_comm, Int.gcd_neg]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at hgcd_mul
    have : g₀ * Int.gcd p₀ q₀ = g₀ * 1 := by simpa using hgcd_mul
    exact Nat.eq_of_mul_eq_mul_left hg₀_pos this
  set S₀ : ℤ := p₀ * (x.val : ℤ) + q₀ * (y.val : ℤ)
  have hm_dvd_gS : (m : ℤ) ∣ (g₀ : ℤ) * S₀ := by
    have h1 : ((g₀ : ℤ) * S₀ : ℤ) = -v₀ * (x.val : ℤ) + u₀ * (y.val : ℤ) := by
      dsimp [S₀]
      calc (g₀ : ℤ) * (p₀ * x.val + q₀ * y.val)
          = ((g₀ : ℤ) * p₀) * x.val + ((g₀ : ℤ) * q₀) * y.val := by ring
        _ = -v₀ * x.val + u₀ * y.val := by rw [hp₀_eq, hq₀_eq]
    rw [h1, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hu_mod, hv_mod]
    ring
  set r : ℕ := Int.gcd (m : ℤ) S₀
  have hr_pos : 0 < r := Int.gcd_pos_iff.mpr (Or.inl (by omega))
  have hr_m : (r : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_left (m : ℤ) S₀
  have hr_S : (r : ℤ) ∣ S₀ := Int.gcd_dvd_right (m : ℤ) S₀
  set d : ℤ := (m : ℤ) / (r : ℤ)
  have hd_pos : 0 < d := Int.ediv_pos_of_pos_of_dvd (by omega) (by omega) hr_m
  have hm_eq : (m : ℤ) = d * (r : ℤ) := (Int.ediv_mul_cancel hr_m).symm
  have hcop_dK : Int.gcd d (S₀ / (r : ℤ)) = 1 := by
    have hgcd_mul : Int.gcd ((r : ℤ) * d) ((r : ℤ) * (S₀ / (r : ℤ))) = r := by
      rw [mul_comm (r : ℤ) d, ← hm_eq, Int.mul_ediv_cancel' hr_S]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at hgcd_mul
    have : r * Int.gcd d (S₀ / (r : ℤ)) = r * 1 := by simpa using hgcd_mul
    exact Nat.eq_of_mul_eq_mul_left hr_pos this
  have hd_dvd_g₀ : d ∣ (g₀ : ℤ) := by
    have hd_dvd_prod : d ∣ (g₀ : ℤ) * (S₀ / (r : ℤ)) := by
      have hmul : (r : ℤ) * d ∣ (r : ℤ) * ((g₀ : ℤ) * (S₀ / (r : ℤ))) := by
        rw [mul_comm (r : ℤ) d, ← hm_eq]
        have : (r : ℤ) * ((g₀ : ℤ) * (S₀ / (r : ℤ))) = (g₀ : ℤ) * S₀ := by
          rw [mul_left_comm, Int.mul_ediv_cancel' hr_S]
        rw [this]
        exact hm_dvd_gS
      exact (Int.mul_dvd_mul_iff_left (by omega)).mp hmul
    have hd_nat_dvd : d.natAbs ∣ g₀ * (S₀ / (r : ℤ)).natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hd_dvd_prod
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hcop_nat : Nat.Coprime d.natAbs (S₀ / (r : ℤ)).natAbs := hcop_dK
    have hd_g₀_nat : d.natAbs ∣ g₀ := hcop_nat.dvd_of_dvd_mul_right hd_nat_dvd
    have : (d.natAbs : ℤ) ∣ (g₀ : ℤ) := Int.ofNat_dvd.mpr hd_g₀_nat
    rwa [Int.natAbs_of_nonneg (le_of_lt hd_pos)] at this
  set c : ℤ := (g₀ : ℤ) / d
  have hc_pos : 0 < c := Int.ediv_pos_of_pos_of_dvd (by omega) (by omega) hd_dvd_g₀
  have hg₀_eq : (g₀ : ℤ) = c * d := (Int.ediv_mul_cancel hd_dvd_g₀).symm
  set p : ℤ := d * p₀
  set q : ℤ := d * q₀
  have hcp : c * p = -v₀ := by
    calc c * p = (c * d) * p₀ := by ring
      _ = (g₀ : ℤ) * p₀ := by rw [hg₀_eq]
      _ = -v₀ := hp₀_eq
  have hcq : c * q = u₀ := by
    calc c * q = (c * d) * q₀ := by ring
      _ = (g₀ : ℤ) * q₀ := by rw [hg₀_eq]
      _ = u₀ := hq₀_eq
  refine ⟨k, hk2, hk_min, hkm, p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h0
    push Not at h0
    have hv0 : v₀ = 0 := by rw [← neg_eq_zero, ← hcp, h0.1, mul_zero]
    have hu0 : u₀ = 0 := by rw [← hcq, h0.2, mul_zero]
    rcases huv_ne with h | h <;> contradiction
  · have hbd : |c * p| ≤ 2 * (k : ℤ) := by rw [hcp, abs_neg]; exact hv_bd
    rw [abs_mul, abs_of_pos hc_pos] at hbd
    calc |p| = 1 * |p| := (one_mul _).symm
      _ ≤ c * |p| := mul_le_mul_of_nonneg_right hc_pos (abs_nonneg p)
      _ ≤ 2 * (k : ℤ) := hbd
  · have hbd : |c * q| ≤ 2 * (k : ℤ) := by rw [hcq]; exact hu_bd
    rw [abs_mul, abs_of_pos hc_pos] at hbd
    calc |q| = 1 * |q| := (one_mul _).symm
      _ ≤ c * |q| := mul_le_mul_of_nonneg_right hc_pos (abs_nonneg q)
      _ ≤ 2 * (k : ℤ) := hbd
  · have hbd : |c * (p + q)| ≤ 2 * (k : ℤ) := by
      have heq : c * (p + q) = u₀ - v₀ := by linear_combination hcq + hcp
      rw [heq]; exact huv_bd
    rw [abs_mul, abs_of_pos hc_pos] at hbd
    calc |p + q| = 1 * |p + q| := (one_mul _).symm
      _ ≤ c * |p + q| := mul_le_mul_of_nonneg_right hc_pos (abs_nonneg (p + q))
      _ ≤ 2 * (k : ℤ) := hbd
  · refine ⟨S₀ / (r : ℤ), ?_⟩
    calc p * (x.val : ℤ) + q * (y.val : ℤ) = d * S₀ := by dsimp [S₀, p, q]; ring
      _ = d * ((r : ℤ) * (S₀ / (r : ℤ))) := by rw [Int.mul_ediv_cancel' hr_S]
      _ = (m : ℤ) * (S₀ / (r : ℤ)) := by rw [← mul_assoc, ← hm_eq]
  · have hdiv_eq : (p * (x.val : ℤ) + q * (y.val : ℤ)) / (m : ℤ) = S₀ / (r : ℤ) := by
      have : p * (x.val : ℤ) + q * (y.val : ℤ) = (m : ℤ) * (S₀ / (r : ℤ)) := by
        calc p * (x.val : ℤ) + q * (y.val : ℤ) = d * S₀ := by dsimp [S₀, p, q]; ring
          _ = d * ((r : ℤ) * (S₀ / (r : ℤ))) := by rw [Int.mul_ediv_cancel' hr_S]
          _ = (m : ℤ) * (S₀ / (r : ℤ)) := by rw [← mul_assoc, ← hm_eq]
      rw [this, Int.mul_ediv_cancel_left _ (by omega)]
    rw [hdiv_eq]
    have hgcd_pq : Int.gcd p q = d.natAbs := by
      dsimp [p, q]
      rw [Int.gcd_mul_left, hp₀q₀_cop, mul_one]
    rw [hgcd_pq]
    have hd_nat : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (le_of_lt hd_pos)
    change Int.gcd (d.natAbs : ℤ) (S₀ / (r : ℤ)) = 1
    rw [hd_nat]
    exact hcop_dK

private lemma interior_T1_of_bary {Vmin Vmid Vmax : ℚ × ℚ}
    (hperm : (Vmin = (0, 1/2) ∧ Vmid = (1/2, 1/2) ∧ Vmax = (1/2, 1)) ∨
             (Vmin = (0, 1/2) ∧ Vmid = (1/2, 1) ∧ Vmax = (1/2, 1/2)) ∨
             (Vmin = (1/2, 1/2) ∧ Vmid = (0, 1/2) ∧ Vmax = (1/2, 1)) ∨
             (Vmin = (1/2, 1/2) ∧ Vmid = (1/2, 1) ∧ Vmax = (0, 1/2)) ∨
             (Vmin = (1/2, 1) ∧ Vmid = (0, 1/2) ∧ Vmax = (1/2, 1/2)) ∨
             (Vmin = (1/2, 1) ∧ Vmid = (1/2, 1/2) ∧ Vmax = (0, 1/2)))
    {t1 t2 t3 : ℚ} (ht1 : 0 < t1) (ht2 : 0 < t2) (ht3 : 0 < t3) (hsum : t1 + t2 + t3 = 1) :
    let w := (t1 * Vmin.1 + t2 * Vmid.1 + t3 * Vmax.1,
              t1 * Vmin.2 + t2 * Vmid.2 + t3 * Vmax.2)
    0 < w.1 ∧ w.1 < 1/2 ∧ 1/2 < w.2 ∧ w.2 < 1 ∧ w.2 - w.1 < 1/2 := by
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · dsimp; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma max_abs_eq_of_mem {u v w R : ℚ}
    (hu : u ≤ R) (hv : v ≤ R) (hw : w ≤ R) (heq : u = R ∨ v = R ∨ w = R) :
    R = max (max u v) w := by
  symm
  refine le_antisymm (max_le (max_le hu hv) hw) ?_
  rcases heq with rfl | rfl | rfl
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_max_right _ _

private lemma max_abs_six_cases (x y z a b c : ℚ)
    (hperm : (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨
             (a = y ∧ b = x ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
             (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x))
    (hab : a ≤ b) (hbc : b ≤ c) :
    c - a = max (max |y - x| |z - y|) |z - x| := by
  have hba : |b - a| ≤ c - a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcb : |c - b| ≤ c - a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hca : |c - a| ≤ c - a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hca_eq : |c - a| = c - a := abs_of_nonneg (by linarith)
  have hac_eq : |a - c| = c - a := by rw [abs_sub_comm]; exact hca_eq
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact max_abs_eq_of_mem hba hcb hca (Or.inr (Or.inr hca_eq))
  · exact max_abs_eq_of_mem hca (by rwa [abs_sub_comm]) hba (Or.inl hca_eq)
  · exact max_abs_eq_of_mem (by rwa [abs_sub_comm]) hca hcb (Or.inr (Or.inl hca_eq))
  · exact max_abs_eq_of_mem (by rwa [abs_sub_comm]) hba (by rwa [abs_sub_comm]) (Or.inl hac_eq)
  · exact max_abs_eq_of_mem hcb (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (Or.inr (Or.inl hac_eq))
  · exact max_abs_eq_of_mem (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (Or.inr (Or.inr hac_eq))

private lemma ratio_lower_bound {m k : ℕ} (hk : 3 ≤ k) (hm19 : 19 ≤ m)
    (hm_lo : 3 * (k - 1) ^ 2 + 3 * (k - 1) + 1 ≤ m)
    {W R : ℚ} (hW_lo : (5 : ℚ) / 2 ≤ W) (hW_hi : W ≤ (k : ℚ))
    (hWR : (W - 1) / W ≤ R) (hR : 0 < R) :
    (m : ℚ) * (1 / 4) * R / W > 1 := by
  have hW_pos : 0 < W := by linarith
  have hmk_ineq : (m : ℚ) * ((k : ℚ) - 1) > 4 * (k : ℚ) ^ 2 := by
    have hk_int : (3 : ℤ) ≤ k := by omega
    have hm_lo' : 3 * (k - 1) ^ 2 + 3 * (k - 1) + 1 ≤ m := hm_lo
    zify [show 1 ≤ k by omega] at hm_lo'
    have h_int : (m : ℤ) * ((k : ℤ) - 1) > 4 * (k : ℤ) ^ 2 := by nlinarith
    exact_mod_cast h_int
  have h1 : (m : ℚ) * (W - 1) / (4 * W ^ 2) ≤ (m : ℚ) * (1 / 4) * R / W := by
    have hW2 : 0 < 4 * W ^ 2 := by positivity
    calc (m : ℚ) * (W - 1) / (4 * W ^ 2) = (m : ℚ) * (1 / 4) * ((W - 1) / W) / W := by field_simp
      _ ≤ (m : ℚ) * (1 / 4) * R / W := by gcongr
  have h2 : 1 < (m : ℚ) * (W - 1) / (4 * W ^ 2) := by
    rw [lt_div_iff₀ (by positivity), one_mul]
    have h_at_52 : (m : ℚ) * ((5 : ℚ) / 2 - 1) > 4 * ((5 : ℚ) / 2) ^ 2 := by
      have : (19 : ℚ) ≤ m := by exact_mod_cast hm19
      linarith
    have hk52 : (0 : ℚ) < (k : ℚ) - (5 : ℚ) / 2 := by
      have : (3 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
    have hid : ((k : ℚ) - (5 : ℚ) / 2) * ((m : ℚ) * (W - 1) - 4 * W ^ 2) =
        ((k : ℚ) - W) * ((m : ℚ) * ((5 : ℚ) / 2 - 1) - 4 * ((5 : ℚ) / 2) ^ 2) +
        (W - (5 : ℚ) / 2) * ((m : ℚ) * ((k : ℚ) - 1) - 4 * (k : ℚ) ^ 2) +
        4 * ((k : ℚ) - (5 : ℚ) / 2) * ((k : ℚ) - W) * (W - (5 : ℚ) / 2) := by ring
    have hterm1 : 0 ≤ ((k : ℚ) - W) * ((m : ℚ) * ((5 : ℚ) / 2 - 1) - 4 * ((5 : ℚ) / 2) ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hW_hi) (by linarith)
    have hterm2 : 0 ≤ (W - (5 : ℚ) / 2) * ((m : ℚ) * ((k : ℚ) - 1) - 4 * (k : ℚ) ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hW_lo) (by linarith)
    have hterm3 : 0 ≤ 4 * ((k : ℚ) - (5 : ℚ) / 2) * ((k : ℚ) - W) * (W - (5 : ℚ) / 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk52.le) (sub_nonneg.mpr hW_hi))
        (sub_nonneg.mpr hW_lo)
    have hpos_sum : 0 < ((k : ℚ) - (5 : ℚ) / 2) * ((m : ℚ) * (W - 1) - 4 * W ^ 2) := by
      rcases eq_or_lt_of_le hW_lo with hW1 | hW1
      · rw [← hW1]; exact mul_pos hk52 (by linarith)
      · have hterm2_pos : 0 < (W - (5 : ℚ) / 2) * ((m : ℚ) * ((k : ℚ) - 1) - 4 * (k : ℚ) ^ 2) :=
          mul_pos (sub_pos.mpr hW1) (sub_pos.mpr hmk_ineq)
        linarith
    by_contra hle
    push Not at hle
    have hle' : (m : ℚ) * (W - 1) - 4 * W ^ 2 ≤ 0 := sub_nonpos.mpr hle
    have : ((k : ℚ) - (5 : ℚ) / 2) * ((m : ℚ) * (W - 1) - 4 * W ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk52.le hle'
    linarith
  linarith

private lemma pick_s_of_half_ints (lmin lmid lmax : ℤ)
    (h1 : lmin ≤ lmid) (h2 : lmid ≤ lmax) (hM : 5 ≤ lmax - lmin) :
    ∃ s : ℤ, (lmin : ℚ) / 2 < (s : ℚ) ∧ (s : ℚ) < (lmax : ℚ) / 2 ∧
      (((s : ℚ) ≤ (lmid : ℚ) / 2 ∧
          ((s : ℚ) - (lmin : ℚ) / 2) / ((lmid : ℚ) / 2 - (lmin : ℚ) / 2) ≥
            (((lmax : ℚ) / 2 - (lmin : ℚ) / 2) - 1) / ((lmax : ℚ) / 2 - (lmin : ℚ) / 2)) ∨
       ((lmid : ℚ) / 2 ≤ (s : ℚ) ∧
          ((lmax : ℚ) / 2 - (s : ℚ)) / ((lmax : ℚ) / 2 - (lmid : ℚ) / 2) ≥
            (((lmax : ℚ) / 2 - (lmin : ℚ) / 2) - 1) / ((lmax : ℚ) / 2 - (lmin : ℚ) / 2))) := by
  set a2 : ℤ := lmid - lmin
  set b2 : ℤ := lmax - lmid
  set W : ℚ := (lmax : ℚ) / 2 - (lmin : ℚ) / 2
  have hW_pos : 0 < W := by
    have : (5 : ℚ) ≤ (lmax : ℚ) - (lmin : ℚ) := by exact_mod_cast hM
    dsimp [W]; linarith
  have hW_div : (W - 1) / W = 1 - 1 / W := by field_simp [ne_of_gt hW_pos]
  have hW_div2 : (W - 1) / W = 1 - (1 / 2 : ℚ) / (W / 2) := by field_simp [ne_of_gt hW_pos]
  by_cases ha0 : a2 = 0
  · set s : ℤ := (lmin + 2) / 2
    have hlt1 : (lmin : ℚ) / 2 < (s : ℚ) := by
      have : (lmin : ℚ) < 2 * (s : ℚ) := by exact_mod_cast (by omega : lmin < 2 * s)
      linarith
    have hlt2 : (s : ℚ) < (lmax : ℚ) / 2 := by
      have : 2 * (s : ℚ) < (lmax : ℚ) := by exact_mod_cast (by omega : 2 * s < lmax)
      linarith
    have hmid_min : (lmid : ℚ) / 2 = (lmin : ℚ) / 2 := by
      have : (lmid : ℚ) = (lmin : ℚ) := by exact_mod_cast (by omega : lmid = lmin)
      linarith
    refine ⟨s, hlt1, hlt2, Or.inr ⟨by linarith, ?_⟩⟩
    rw [show (lmax : ℚ) / 2 - (lmid : ℚ) / 2 = W by dsimp [W]; linarith]
    have hs_dist : (s : ℚ) - (lmin : ℚ) / 2 ≤ 1 := by
      have : 2 * (s : ℚ) ≤ (lmin : ℚ) + 2 := by exact_mod_cast (by omega : 2 * s ≤ lmin + 2)
      linarith
    have heq1 : ((lmax : ℚ) / 2 - (s : ℚ)) / W = 1 - ((s : ℚ) - (lmin : ℚ) / 2) / W := by
      rw [show (lmax : ℚ) / 2 - (s : ℚ) = W - ((s : ℚ) - (lmin : ℚ) / 2) by dsimp [W]; ring]
      field_simp [ne_of_gt hW_pos]
    have hle1 : ((s : ℚ) - (lmin : ℚ) / 2) / W ≤ 1 / W :=
      div_le_div_of_nonneg_right hs_dist hW_pos.le
    change ((lmax : ℚ) / 2 - (s : ℚ)) / W ≥ (W - 1) / W
    linarith
  · by_cases hb0 : b2 = 0
    · set s : ℤ := (lmax - 1) / 2
      have hlt1 : (lmin : ℚ) / 2 < (s : ℚ) := by
        have : (lmin : ℚ) < 2 * (s : ℚ) := by exact_mod_cast (by omega : lmin < 2 * s)
        linarith
      have hlt2 : (s : ℚ) < (lmax : ℚ) / 2 := by
        have : 2 * (s : ℚ) < (lmax : ℚ) := by exact_mod_cast (by omega : 2 * s < lmax)
        linarith
      have hmid_max : (lmid : ℚ) / 2 = (lmax : ℚ) / 2 := by
        have : (lmid : ℚ) = (lmax : ℚ) := by exact_mod_cast (by omega : lmid = lmax)
        linarith
      refine ⟨s, hlt1, hlt2, Or.inl ⟨by linarith, ?_⟩⟩
      rw [show (lmid : ℚ) / 2 - (lmin : ℚ) / 2 = W by dsimp [W]; linarith]
      have hs_dist : (lmax : ℚ) / 2 - (s : ℚ) ≤ 1 := by
        have : (lmax : ℚ) - 2 ≤ 2 * (s : ℚ) := by exact_mod_cast (by omega : lmax - 2 ≤ 2 * s)
        linarith
      have heq1 : ((s : ℚ) - (lmin : ℚ) / 2) / W = 1 - ((lmax : ℚ) / 2 - (s : ℚ)) / W := by
        rw [show (s : ℚ) - (lmin : ℚ) / 2 = W - ((lmax : ℚ) / 2 - (s : ℚ)) by dsimp [W]; ring]
        field_simp [ne_of_gt hW_pos]
      have hle1 : ((lmax : ℚ) / 2 - (s : ℚ)) / W ≤ 1 / W :=
        div_le_div_of_nonneg_right hs_dist hW_pos.le
      change ((s : ℚ) - (lmin : ℚ) / 2) / W ≥ (W - 1) / W
      linarith
    · by_cases heven : lmid % 2 = 0
      · set s : ℤ := lmid / 2
        have h2s : 2 * s = lmid := by omega
        have hs_eq : (s : ℚ) = (lmid : ℚ) / 2 := by
          have : 2 * (s : ℚ) = (lmid : ℚ) := by exact_mod_cast h2s
          linarith
        have hlt1 : (lmin : ℚ) / 2 < (s : ℚ) := by
          have : (lmin : ℚ) < (lmid : ℚ) := by exact_mod_cast (by omega : lmin < lmid)
          linarith
        have hlt2 : (s : ℚ) < (lmax : ℚ) / 2 := by
          have : (lmid : ℚ) < (lmax : ℚ) := by exact_mod_cast (by omega : lmid < lmax)
          linarith
        refine ⟨s, hlt1, hlt2, Or.inl ⟨le_of_eq hs_eq, ?_⟩⟩
        rw [hs_eq, div_self (by linarith)]
        change 1 ≥ (W - 1) / W
        exact (div_le_one hW_pos).mpr (by linarith)
      · by_cases hab_cmp : b2 ≤ a2
        · set s : ℤ := (lmid - 1) / 2
          have hlt1 : (lmin : ℚ) / 2 < (s : ℚ) := by
            have : (lmin : ℚ) < 2 * (s : ℚ) := by exact_mod_cast (by omega : lmin < 2 * s)
            linarith
          have hlt2 : (s : ℚ) < (lmax : ℚ) / 2 := by
            have : 2 * (s : ℚ) < (lmax : ℚ) := by exact_mod_cast (by omega : 2 * s < lmax)
            linarith
          have hmid_le : (s : ℚ) ≤ (lmid : ℚ) / 2 := by
            have : 2 * (s : ℚ) ≤ (lmid : ℚ) := by exact_mod_cast (by omega : 2 * s ≤ lmid)
            linarith
          refine ⟨s, hlt1, hlt2, Or.inl ⟨hmid_le, ?_⟩⟩
          have hmid_min : (lmid : ℚ) / 2 - (lmin : ℚ) / 2 ≥ W / 2 := by
            have : 2 * ((lmid : ℚ) - (lmin : ℚ)) ≥ (lmax : ℚ) - (lmin : ℚ) := by
              exact_mod_cast (by omega : 2 * a2 ≥ lmax - lmin)
            dsimp [W]; linarith
          have hs_dist : (lmid : ℚ) / 2 - (s : ℚ) = 1 / 2 := by
            have : (lmid : ℚ) - 2 * (s : ℚ) = 1 := by exact_mod_cast (by omega : lmid - 2 * s = 1)
            linarith
          have hdiv_pos : 0 < (lmid : ℚ) / 2 - (lmin : ℚ) / 2 := by linarith
          have hdiv2 : (lmid : ℚ) - (lmin : ℚ) ≠ 0 := by linarith
          have heq1 : ((s : ℚ) - (lmin : ℚ) / 2) / ((lmid : ℚ) / 2 - (lmin : ℚ) / 2) =
              1 - (1 / 2 : ℚ) / ((lmid : ℚ) / 2 - (lmin : ℚ) / 2) := by
            rw [show (s : ℚ) - (lmin : ℚ) / 2 = ((lmid : ℚ) / 2 - (lmin : ℚ) / 2) - (1 / 2 : ℚ) by linarith]
            field_simp [hdiv2]
          have hle1 : (1 / 2 : ℚ) / ((lmid : ℚ) / 2 - (lmin : ℚ) / 2) ≤ (1 / 2 : ℚ) / (W / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hmid_min
          change ((s : ℚ) - (lmin : ℚ) / 2) / ((lmid : ℚ) / 2 - (lmin : ℚ) / 2) ≥ (W - 1) / W
          linarith
        · set s : ℤ := (lmid + 1) / 2
          have hlt1 : (lmin : ℚ) / 2 < (s : ℚ) := by
            have : (lmin : ℚ) < 2 * (s : ℚ) := by exact_mod_cast (by omega : lmin < 2 * s)
            linarith
          have hlt2 : (s : ℚ) < (lmax : ℚ) / 2 := by
            have : 2 * (s : ℚ) < (lmax : ℚ) := by exact_mod_cast (by omega : 2 * s < lmax)
            linarith
          have hmid_le : (lmid : ℚ) / 2 ≤ (s : ℚ) := by
            have : (lmid : ℚ) ≤ 2 * (s : ℚ) := by exact_mod_cast (by omega : lmid ≤ 2 * s)
            linarith
          refine ⟨s, hlt1, hlt2, Or.inr ⟨hmid_le, ?_⟩⟩
          have hmax_mid : (lmax : ℚ) / 2 - (lmid : ℚ) / 2 ≥ W / 2 := by
            have : 2 * ((lmax : ℚ) - (lmid : ℚ)) ≥ (lmax : ℚ) - (lmin : ℚ) := by
              exact_mod_cast (by omega : 2 * b2 ≥ lmax - lmin)
            dsimp [W]; linarith
          have hs_dist : (s : ℚ) - (lmid : ℚ) / 2 = 1 / 2 := by
            have : 2 * (s : ℚ) - (lmid : ℚ) = 1 := by exact_mod_cast (by omega : 2 * s - lmid = 1)
            linarith
          have hdiv_pos : 0 < (lmax : ℚ) / 2 - (lmid : ℚ) / 2 := by linarith
          have hdiv2 : (lmax : ℚ) - (lmid : ℚ) ≠ 0 := by linarith
          have heq1 : ((lmax : ℚ) / 2 - (s : ℚ)) / ((lmax : ℚ) / 2 - (lmid : ℚ) / 2) =
              1 - (1 / 2 : ℚ) / ((lmax : ℚ) / 2 - (lmid : ℚ) / 2) := by
            rw [show (lmax : ℚ) / 2 - (s : ℚ) = ((lmax : ℚ) / 2 - (lmid : ℚ) / 2) - (1 / 2 : ℚ) by linarith]
            field_simp [hdiv2]
          have hle1 : (1 / 2 : ℚ) / ((lmax : ℚ) / 2 - (lmid : ℚ) / 2) ≤ (1 / 2 : ℚ) / (W / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) hmax_mid
          change ((lmax : ℚ) / 2 - (s : ℚ)) / ((lmax : ℚ) / 2 - (lmid : ℚ) / 2) ≥ (W - 1) / W
          linarith

private lemma bezout_xy (m x y : ℕ) (hgcd : Nat.gcd m (Nat.gcd x y) = 1) :
    ∃ α β : ℤ, α * (x : ℤ) + β * (y : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
  have h1 : (Nat.gcd x y : ℤ) =
      (Int.gcdA (x : ℤ) (y : ℤ)) * (x : ℤ) + (Int.gcdB (x : ℤ) (y : ℤ)) * (y : ℤ) := by
    have := Int.gcd_eq_gcd_ab (x : ℤ) (y : ℤ)
    rw [show Int.gcd (x : ℤ) (y : ℤ) = Nat.gcd x y by rfl] at this
    linarith
  have h2 : (1 : ℤ) = Int.gcdA (m : ℤ) (Nat.gcd x y : ℤ) * (m : ℤ) +
      Int.gcdB (m : ℤ) (Nat.gcd x y : ℤ) * (Nat.gcd x y : ℤ) := by
    have := Int.gcd_eq_gcd_ab (m : ℤ) (Nat.gcd x y : ℤ)
    rw [show Int.gcd (m : ℤ) (Nat.gcd x y : ℤ) = Nat.gcd m (Nat.gcd x y) by rfl, hgcd, Nat.cast_one] at this
    linarith
  set C := Int.gcdB (m : ℤ) (Nat.gcd x y : ℤ)
  refine ⟨C * Int.gcdA (x : ℤ) (y : ℤ), C * Int.gcdB (x : ℤ) (y : ℤ), ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨Int.gcdA (m : ℤ) (Nat.gcd x y : ℤ), ?_⟩
  calc (1 : ℤ) - (C * Int.gcdA (x : ℤ) (y : ℤ) * (x : ℤ) + C * Int.gcdB (x : ℤ) (y : ℤ) * (y : ℤ))
      = 1 - C * (Int.gcdA (x : ℤ) (y : ℤ) * (x : ℤ) + Int.gcdB (x : ℤ) (y : ℤ) * (y : ℤ)) := by ring
    _ = 1 - C * (Nat.gcd x y : ℤ) := by rw [← h1]
    _ = (m : ℤ) * Int.gcdA (m : ℤ) (Nat.gcd x y : ℤ) := by linarith

private lemma slice_triangle_T1 {m k : ℕ} (hk : 3 ≤ k) (hm19 : 19 ≤ m)
    (hm_lo : 3 * (k - 1) ^ 2 + 3 * (k - 1) + 1 ≤ m)
    (p q : ℤ) (hp_bd : |p| ≤ 2 * (k : ℤ)) (hq_bd : |q| ≤ 2 * (k : ℤ)) (hpq_bd : |p + q| ≤ 2 * (k : ℤ))
    (hpq_big : 5 ≤ max (max |p| |q|) |p + q|) :
    let L : ℚ × ℚ → ℚ := fun v => (p : ℚ) * v.1 + (q : ℚ) * v.2
    ∃ Vmin Vmax : ℚ × ℚ, ∃ s : ℤ, ∃ P1 P2 : ℚ × ℚ,
      L Vmin < L Vmax ∧
      L Vmax - L Vmin = (max (max |p| |q|) |p + q| : ℤ) / 2 ∧
      L Vmin < (s : ℚ) ∧ (s : ℚ) < L Vmax ∧ L P1 = (s : ℚ) ∧ L P2 = (s : ℚ) ∧
      (∀ θ : ℚ, 0 < θ → θ < 1 →
        let w := ((1 - θ) * P1.1 + θ * P2.1, (1 - θ) * P1.2 + θ * P2.2)
        0 < w.1 ∧ w.1 < 1/2 ∧ 1/2 < w.2 ∧ w.2 < 1 ∧ w.2 - w.1 < 1/2) ∧
      (m : ℚ) * |(P2.1 - P1.1) * (Vmax.2 - Vmin.2) - (P2.2 - P1.2) * (Vmax.1 - Vmin.1)| /
        (L Vmax - L Vmin) > 1 := by
  dsimp only
  let L : ℚ × ℚ → ℚ := fun v => (p : ℚ) * v.1 + (q : ℚ) * v.2
  let V0 : ℚ × ℚ := (0, 1/2)
  let V1 : ℚ × ℚ := (1/2, 1/2)
  let V2 : ℚ × ℚ := (1/2, 1)
  have hperm_ex : ∃ Vmin Vmid Vmax : ℚ × ℚ,
      ((Vmin = V0 ∧ Vmid = V1 ∧ Vmax = V2) ∨
       (Vmin = V0 ∧ Vmid = V2 ∧ Vmax = V1) ∨
       (Vmin = V1 ∧ Vmid = V0 ∧ Vmax = V2) ∨
       (Vmin = V1 ∧ Vmid = V2 ∧ Vmax = V0) ∨
       (Vmin = V2 ∧ Vmid = V0 ∧ Vmax = V1) ∨
       (Vmin = V2 ∧ Vmid = V1 ∧ Vmax = V0)) ∧
      L Vmin ≤ L Vmid ∧ L Vmid ≤ L Vmax ∧
      L Vmax - L Vmin = (max (max |p| |q|) |p + q| : ℤ) / 2 ∧
      |(Vmid.1 - Vmin.1) * (Vmax.2 - Vmin.2) - (Vmid.2 - Vmin.2) * (Vmax.1 - Vmin.1)| = 1/4 := by
    have hL01 : L V1 - L V0 = (p : ℚ) / 2 := by dsimp [L, V0, V1]; ring
    have hL21 : L V2 - L V1 = (q : ℚ) / 2 := by dsimp [L, V1, V2]; ring
    have hL20 : L V2 - L V0 = ((p + q : ℤ) : ℚ) / 2 := by dsimp [L, V0, V2]; push_cast; ring
    have hdet : ∀ A B C : ℚ × ℚ,
        (A = V0 ∧ B = V1 ∧ C = V2) ∨ (A = V0 ∧ B = V2 ∧ C = V1) ∨
        (A = V1 ∧ B = V0 ∧ C = V2) ∨ (A = V1 ∧ B = V2 ∧ C = V0) ∨
        (A = V2 ∧ B = V0 ∧ C = V1) ∨ (A = V2 ∧ B = V1 ∧ C = V0) →
        |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| = 1/4 := by
      intro A B C h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num [V0, V1, V2]
    have hmax_q : ((max (max |p| |q|) |p + q| : ℤ) : ℚ) / 2 =
        max (max |L V1 - L V0| |L V2 - L V1|) |L V2 - L V0| := by
      rw [hL01, hL21, hL20]
      have hcast_max : ((max (max |p| |q|) |p + q| : ℤ) : ℚ) =
          max (max |(p : ℚ)| |(q : ℚ)|) |((p + q : ℤ) : ℚ)| := by
        simp only [Int.cast_max, Int.cast_abs]
      have hmax_half : ∀ a b : ℚ, max a b / 2 = max (a / 2) (b / 2) := fun a b => by
        rcases le_total a b with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]
        · rw [max_eq_left h, max_eq_left (by linarith)]
      rw [hcast_max, hmax_half, hmax_half]
      have h2pos : (0 : ℚ) < 2 := by norm_num
      simp only [abs_div, abs_of_pos h2pos]
    rcases le_total (L V0) (L V1) with h01 | h10
    · rcases le_total (L V1) (L V2) with h12 | h21
      · refine ⟨V0, V1, V2, Or.inl ⟨rfl, rfl, rfl⟩, h01, h12, ?_, hdet _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        rw [hmax_q]; exact max_abs_six_cases _ _ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩) h01 h12
      · rcases le_total (L V0) (L V2) with h02 | h20
        · refine ⟨V0, V2, V1, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), h02, h21, ?_,
            hdet _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
          rw [hmax_q]; exact max_abs_six_cases _ _ _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h02 h21
        · refine ⟨V2, V0, V1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))), h20, h01, ?_,
            hdet _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩
          rw [hmax_q]; exact max_abs_six_cases _ _ _ _ _ _
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) h20 h01
    · rcases le_total (L V0) (L V2) with h02 | h20
      · refine ⟨V1, V0, V2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), h10, h02, ?_,
          hdet _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
        rw [hmax_q]; exact max_abs_six_cases _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) h10 h02
      · rcases le_total (L V1) (L V2) with h12 | h21
        · refine ⟨V1, V2, V0, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), h12, h20, ?_,
            hdet _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
          rw [hmax_q]; exact max_abs_six_cases _ _ _ _ _ _
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) h12 h20
        · refine ⟨V2, V1, V0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))), h21, h10, ?_,
            hdet _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))⟩
          rw [hmax_q]; exact max_abs_six_cases _ _ _ _ _ _
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) h21 h10
  rcases hperm_ex with ⟨Vmin, Vmid, Vmax, hperm, hLmin_mid, hLmid_max, hW_eq, hdet⟩
  have hL2_ex : ∃ lmin lmid lmax : ℤ,
      L Vmin = (lmin : ℚ) / 2 ∧ L Vmid = (lmid : ℚ) / 2 ∧ L Vmax = (lmax : ℚ) / 2 := by
    have h0 : L V0 = (q : ℚ) / 2 := by dsimp [L, V0]; ring
    have h1 : L V1 = ((p + q : ℤ) : ℚ) / 2 := by dsimp [L, V1]; push_cast; ring
    have h2 : L V2 = ((p + 2 * q : ℤ) : ℚ) / 2 := by dsimp [L, V2]; push_cast; ring
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨q, p + q, p + 2 * q, h0, h1, h2⟩
    · exact ⟨q, p + 2 * q, p + q, h0, h2, h1⟩
    · exact ⟨p + q, q, p + 2 * q, h1, h0, h2⟩
    · exact ⟨p + q, p + 2 * q, q, h1, h2, h0⟩
    · exact ⟨p + 2 * q, q, p + q, h2, h0, h1⟩
    · exact ⟨p + 2 * q, p + q, q, h2, h1, h0⟩
  rcases hL2_ex with ⟨lmin, lmid, lmax, hLmin_eq, hLmid_eq, hLmax_eq⟩
  set M : ℤ := max (max |p| |q|) |p + q|
  set W : ℚ := L Vmax - L Vmin
  have hW_pos : 0 < W := by
    have h5 : (5 : ℚ) ≤ M := by exact_mod_cast hpq_big
    linarith [hW_eq]
  have hM_le : M ≤ 2 * (k : ℤ) := max_le (max_le hp_bd hq_bd) hpq_bd
  have hW_lo : (5 : ℚ) / 2 ≤ W := by
    rw [hW_eq]
    have h5 : (5 : ℚ) ≤ ((max (max |p| |q|) |p + q| : ℤ) : ℚ) := by exact_mod_cast hpq_big
    linarith
  have hW_hi : W ≤ (k : ℚ) := by
    rw [hW_eq]
    have hMk : ((max (max |p| |q|) |p + q| : ℤ) : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast hM_le
    linarith
  have hL_aff : ∀ A B : ℚ × ℚ, ∀ t : ℚ,
      L ((1 - t) * A.1 + t * B.1, (1 - t) * A.2 + t * B.2) = (1 - t) * L A + t * L B := by
    intro A B t; dsimp [L]; ring
  have hcase_left : ∀ s : ℤ, L Vmin < (s : ℚ) → (s : ℚ) ≤ L Vmid → (s : ℚ) < L Vmax →
      ((s : ℚ) - L Vmin) / (L Vmid - L Vmin) ≥ (W - 1) / W →
      ∃ P1 P2 : ℚ × ℚ, L P1 = (s : ℚ) ∧ L P2 = (s : ℚ) ∧
      (∀ θ : ℚ, 0 < θ → θ < 1 →
        let w := ((1 - θ) * P1.1 + θ * P2.1, (1 - θ) * P1.2 + θ * P2.2)
        0 < w.1 ∧ w.1 < 1/2 ∧ 1/2 < w.2 ∧ w.2 < 1 ∧ w.2 - w.1 < 1/2) ∧
      (m : ℚ) * |(P2.1 - P1.1) * (Vmax.2 - Vmin.2) - (P2.2 - P1.2) * (Vmax.1 - Vmin.1)| / W > 1 := by
    intro s hs_lo hs_mid hs_hi hrat
    have hmid_gt : 0 < L Vmid - L Vmin := by linarith
    set α : ℚ := ((s : ℚ) - L Vmin) / W
    set β : ℚ := ((s : ℚ) - L Vmin) / (L Vmid - L Vmin)
    have hα_pos : 0 < α := div_pos (by linarith) hW_pos
    have hα_lt : α < 1 := by rw [div_lt_one hW_pos]; dsimp [W]; linarith
    have hβ_pos : 0 < β := div_pos (by linarith) hmid_gt
    have hβ_le : β ≤ 1 := (div_le_one hmid_gt).mpr (by linarith)
    let P1 : ℚ × ℚ := ((1 - α) * Vmin.1 + α * Vmax.1, (1 - α) * Vmin.2 + α * Vmax.2)
    let P2 : ℚ × ℚ := ((1 - β) * Vmin.1 + β * Vmid.1, (1 - β) * Vmin.2 + β * Vmid.2)
    refine ⟨P1, P2, ?_, ?_, ?_, ?_⟩
    · rw [show P1 = ((1 - α) * Vmin.1 + α * Vmax.1, (1 - α) * Vmin.2 + α * Vmax.2) from rfl, hL_aff]
      calc (1 - α) * L Vmin + α * L Vmax = L Vmin + α * (L Vmax - L Vmin) := by ring
        _ = L Vmin + (↑s - L Vmin) := by dsimp [α, W]; rw [div_mul_cancel₀ _ (ne_of_gt hW_pos)]
        _ = ↑s := by ring
    · rw [show P2 = ((1 - β) * Vmin.1 + β * Vmid.1, (1 - β) * Vmin.2 + β * Vmid.2) from rfl, hL_aff]
      calc (1 - β) * L Vmin + β * L Vmid = L Vmin + β * (L Vmid - L Vmin) := by ring
        _ = L Vmin + (↑s - L Vmin) := by dsimp [β]; rw [div_mul_cancel₀ _ (ne_of_gt hmid_gt)]
        _ = ↑s := by ring
    · intro θ hθ0 hθ1
      dsimp
      set t1 := (1 - θ) * (1 - α) + θ * (1 - β)
      set t2 := θ * β
      set t3 := (1 - θ) * α
      have ht1 : 0 < t1 := by
        have : 0 < (1 - θ) * (1 - α) := mul_pos (by linarith) (by linarith)
        have : 0 ≤ θ * (1 - β) := mul_nonneg (by linarith) (by linarith)
        linarith
      have ht2 : 0 < t2 := mul_pos hθ0 hβ_pos
      have ht3 : 0 < t3 := mul_pos (by linarith) hα_pos
      have hsum : t1 + t2 + t3 = 1 := by dsimp [t1, t2, t3]; ring
      have hcomb1 : (1 - θ) * P1.1 + θ * P2.1 = t1 * Vmin.1 + t2 * Vmid.1 + t3 * Vmax.1 := by
        dsimp [P1, P2, t1, t2, t3]; ring
      have hcomb2 : (1 - θ) * P1.2 + θ * P2.2 = t1 * Vmin.2 + t2 * Vmid.2 + t3 * Vmax.2 := by
        dsimp [P1, P2, t1, t2, t3]; ring
      rw [hcomb1, hcomb2]
      exact interior_T1_of_bary hperm ht1 ht2 ht3 hsum
    · have hdet_eq : |(P2.1 - P1.1) * (Vmax.2 - Vmin.2) - (P2.2 - P1.2) * (Vmax.1 - Vmin.1)| =
          β * (1 / 4) := by
        have hid : (P2.1 - P1.1) * (Vmax.2 - Vmin.2) - (P2.2 - P1.2) * (Vmax.1 - Vmin.1) =
            β * ((Vmid.1 - Vmin.1) * (Vmax.2 - Vmin.2) - (Vmid.2 - Vmin.2) * (Vmax.1 - Vmin.1)) := by
          dsimp [P1, P2]; ring
        rw [hid, abs_mul, abs_of_pos hβ_pos, hdet]
      rw [hdet_eq, show (m : ℚ) * (β * (1 / 4)) / W = (m : ℚ) * (1 / 4) * β / W by ring]
      exact ratio_lower_bound hk hm19 hm_lo hW_lo hW_hi hrat hβ_pos
  have hcase_right : ∀ s : ℤ, L Vmin < (s : ℚ) → L Vmid ≤ (s : ℚ) → (s : ℚ) < L Vmax →
      (L Vmax - (s : ℚ)) / (L Vmax - L Vmid) ≥ (W - 1) / W →
      ∃ P1 P2 : ℚ × ℚ, L P1 = (s : ℚ) ∧ L P2 = (s : ℚ) ∧
      (∀ θ : ℚ, 0 < θ → θ < 1 →
        let w := ((1 - θ) * P1.1 + θ * P2.1, (1 - θ) * P1.2 + θ * P2.2)
        0 < w.1 ∧ w.1 < 1/2 ∧ 1/2 < w.2 ∧ w.2 < 1 ∧ w.2 - w.1 < 1/2) ∧
      (m : ℚ) * |(P2.1 - P1.1) * (Vmax.2 - Vmin.2) - (P2.2 - P1.2) * (Vmax.1 - Vmin.1)| / W > 1 := by
    intro s hs_lo hs_mid hs_hi hrat
    have hmax_gt : 0 < L Vmax - L Vmid := by linarith
    set α : ℚ := (L Vmax - (s : ℚ)) / W
    set γ : ℚ := (L Vmax - (s : ℚ)) / (L Vmax - L Vmid)
    have hα_pos : 0 < α := div_pos (by linarith) hW_pos
    have hα_lt : α < 1 := by rw [div_lt_one hW_pos]; dsimp [W]; linarith
    have hγ_pos : 0 < γ := div_pos (by linarith) hmax_gt
    have hγ_le : γ ≤ 1 := (div_le_one hmax_gt).mpr (by linarith)
    let P1 : ℚ × ℚ := (α * Vmin.1 + (1 - α) * Vmax.1, α * Vmin.2 + (1 - α) * Vmax.2)
    let P2 : ℚ × ℚ := (γ * Vmid.1 + (1 - γ) * Vmax.1, γ * Vmid.2 + (1 - γ) * Vmax.2)
    refine ⟨P1, P2, ?_, ?_, ?_, ?_⟩
    · rw [show P1 = ((1 - (1 - α)) * Vmin.1 + (1 - α) * Vmax.1,
          (1 - (1 - α)) * Vmin.2 + (1 - α) * Vmax.2) by ext <;> ring, hL_aff]
      calc (1 - (1 - α)) * L Vmin + (1 - α) * L Vmax = L Vmax - α * (L Vmax - L Vmin) := by ring
        _ = L Vmax - (L Vmax - ↑s) := by dsimp [α, W]; rw [div_mul_cancel₀ _ (ne_of_gt hW_pos)]
        _ = ↑s := by ring
    · rw [show P2 = ((1 - (1 - γ)) * Vmid.1 + (1 - γ) * Vmax.1,
          (1 - (1 - γ)) * Vmid.2 + (1 - γ) * Vmax.2) by ext <;> ring, hL_aff]
      calc (1 - (1 - γ)) * L Vmid + (1 - γ) * L Vmax = L Vmax - γ * (L Vmax - L Vmid) := by ring
        _ = L Vmax - (L Vmax - ↑s) := by dsimp [γ]; rw [div_mul_cancel₀ _ (ne_of_gt hmax_gt)]
        _ = ↑s := by ring
    · intro θ hθ0 hθ1
      dsimp
      set t1 := (1 - θ) * α
      set t2 := θ * γ
      set t3 := (1 - θ) * (1 - α) + θ * (1 - γ)
      have ht1 : 0 < t1 := mul_pos (by linarith) hα_pos
      have ht2 : 0 < t2 := mul_pos hθ0 hγ_pos
      have ht3 : 0 < t3 := by
        have : 0 < (1 - θ) * (1 - α) := mul_pos (by linarith) (by linarith)
        have : 0 ≤ θ * (1 - γ) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hsum : t1 + t2 + t3 = 1 := by dsimp [t1, t2, t3]; ring
      have hcomb1 : (1 - θ) * P1.1 + θ * P2.1 = t1 * Vmin.1 + t2 * Vmid.1 + t3 * Vmax.1 := by
        dsimp [P1, P2, t1, t2, t3]; ring
      have hcomb2 : (1 - θ) * P1.2 + θ * P2.2 = t1 * Vmin.2 + t2 * Vmid.2 + t3 * Vmax.2 := by
        dsimp [P1, P2, t1, t2, t3]; ring
      rw [hcomb1, hcomb2]
      exact interior_T1_of_bary hperm ht1 ht2 ht3 hsum
    · have hdet_eq : |(P2.1 - P1.1) * (Vmax.2 - Vmin.2) - (P2.2 - P1.2) * (Vmax.1 - Vmin.1)| =
          γ * (1 / 4) := by
        have hid : (P2.1 - P1.1) * (Vmax.2 - Vmin.2) - (P2.2 - P1.2) * (Vmax.1 - Vmin.1) =
            γ * ((Vmid.1 - Vmin.1) * (Vmax.2 - Vmin.2) - (Vmid.2 - Vmin.2) * (Vmax.1 - Vmin.1)) := by
          dsimp [P1, P2]; ring
        rw [hid, abs_mul, abs_of_pos hγ_pos, hdet]
      rw [hdet_eq, show (m : ℚ) * (γ * (1 / 4)) / W = (m : ℚ) * (1 / 4) * γ / W by ring]
      exact ratio_lower_bound hk hm19 hm_lo hW_lo hW_hi hrat hγ_pos
  have hM_5 : 5 ≤ lmax - lmin := by
    have h1 : ((lmax - lmin : ℤ) : ℚ) / 2 = (M : ℚ) / 2 := by
      rw [← hW_eq]; dsimp [W]; rw [hLmax_eq, hLmin_eq]; push_cast; ring
    have h2 : lmax - lmin = M := by exact_mod_cast (by linarith : ((lmax - lmin : ℤ) : ℚ) = M)
    omega
  have hl1 : lmin ≤ lmid := by
    have : (lmin : ℚ) / 2 ≤ (lmid : ℚ) / 2 := by rw [← hLmin_eq, ← hLmid_eq]; exact hLmin_mid
    exact_mod_cast (by linarith : (lmin : ℚ) ≤ lmid)
  have hl2 : lmid ≤ lmax := by
    have : (lmid : ℚ) / 2 ≤ (lmax : ℚ) / 2 := by rw [← hLmid_eq, ← hLmax_eq]; exact hLmid_max
    exact_mod_cast (by linarith : (lmid : ℚ) ≤ lmax)
  rcases pick_s_of_half_ints lmin lmid lmax hl1 hl2 hM_5 with ⟨s, hs1, hs2, hlr⟩
  have hs_lo : L Vmin < (s : ℚ) := by rwa [hLmin_eq]
  have hs_hi : (s : ℚ) < L Vmax := by rwa [hLmax_eq]
  have hW_half : (lmax : ℚ) / 2 - (lmin : ℚ) / 2 = W := by dsimp [W]; rw [hLmax_eq, hLmin_eq]
  refine ⟨Vmin, Vmax, s, ?_⟩
  rcases hlr with ⟨hmid, hrat⟩ | ⟨hmid, hrat⟩
  · have hs_mid : (s : ℚ) ≤ L Vmid := by rwa [hLmid_eq]
    rw [hW_half, ← hLmin_eq, ← hLmid_eq] at hrat
    rcases hcase_left s hs_lo hs_mid hs_hi hrat with ⟨P1, P2, h1, h2, h3, h4⟩
    exact ⟨P1, P2, by linarith, hW_eq, hs_lo, hs_hi, h1, h2, h3, h4⟩
  · have hs_mid : L Vmid ≤ (s : ℚ) := by rwa [hLmid_eq]
    rw [hW_half, ← hLmax_eq, ← hLmid_eq] at hrat
    rcases hcase_right s hs_lo hs_mid hs_hi hrat with ⟨P1, P2, h1, h2, h3, h4⟩
    exact ⟨P1, P2, by linarith, hW_eq, hs_lo, hs_hi, h1, h2, h3, h4⟩

lemma threeGoodGaps_of_large_rel {m k : ℕ} (hk : 3 ≤ k)
    (hm_lo : 3 * (k - 1) ^ 2 + 3 * (k - 1) + 1 ≤ m)
    (x y : ZMod m) (hgcd : Nat.gcd m (Nat.gcd x.val y.val) = 1)
    (p q : ℤ) (hp_bd : |p| ≤ 2 * (k : ℤ)) (hq_bd : |q| ≤ 2 * (k : ℤ)) (hpq_bd : |p + q| ≤ 2 * (k : ℤ))
    (hpq_big : 5 ≤ max (max |p| |q|) |p + q|)
    (hdvd : (m : ℤ) ∣ p * (x.val : ℤ) + q * (y.val : ℤ))
    (hcop : Int.gcd (Int.gcd p q) ((p * (x.val : ℤ) + q * (y.val : ℤ)) / (m : ℤ)) = 1) :
    ∃ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * x, (t : ZMod m) * y} : Finset (ZMod m)) := by
  have hm_pos : 0 < m := by nlinarith
  have : NeZero m := ⟨by omega⟩
  have hm_ge19 : 19 ≤ m := by
    have hk1 : 2 ≤ k - 1 := by omega
    nlinarith
  set K : ℤ := (p * (x.val : ℤ) + q * (y.val : ℤ)) / (m : ℤ)
  have hK_eq : p * (x.val : ℤ) + q * (y.val : ℤ) = (m : ℤ) * K :=
    (Int.mul_ediv_cancel' hdvd).symm
  let L : ℚ × ℚ → ℚ := fun v => (p : ℚ) * v.1 + (q : ℚ) * v.2
  rcases slice_triangle_T1 hk hm_ge19 hm_lo p q hp_bd hq_bd hpq_bd hpq_big with
    ⟨Vmin, Vmax, s, P1, P2, hVlt, hW_eq, hs_lo, hs_hi, hLP1, hLP2, hseg, hdelta_gt⟩
  set W : ℚ := L Vmax - L Vmin
  have hW_pos : 0 < W := sub_pos.mpr hVlt
  -- Bezout to find w0 with L w0 = s
  have hgcd_pqK : Int.gcd (Int.gcd p q) K = 1 := hcop
  have hbez1 : ∃ a1 b1 : ℤ, a1 * p + b1 * q = (Int.gcd p q : ℤ) :=
    ⟨Int.gcdA p q, Int.gcdB p q, by linarith [Int.gcd_eq_gcd_ab p q]⟩
  have hbez2 : ∃ c1 c2 : ℤ, c1 * (Int.gcd p q : ℤ) + c2 * K = 1 :=
    ⟨Int.gcdA (Int.gcd p q : ℤ) K, Int.gcdB (Int.gcd p q : ℤ) K, by
      have := Int.gcd_eq_gcd_ab (Int.gcd p q : ℤ) K
      rw [show Int.gcd (Int.gcd p q : ℤ) K = Int.gcd (Int.gcd p q) K from rfl, hgcd_pqK,
        Nat.cast_one] at this
      linarith⟩
  rcases hbez1 with ⟨a1, b1, hab1⟩
  rcases hbez2 with ⟨c1, c2, hc12⟩
  set a : ℤ := s * c1 * a1
  set b : ℤ := s * c1 * b1
  set c : ℤ := s * c2
  have habc_eq : p * a + q * b + K * c = s := by
    calc p * a + q * b + K * c = s * (c1 * (a1 * p + b1 * q) + c2 * K) := by dsimp [a, b, c]; ring
      _ = s * (c1 * (Int.gcd p q : ℤ) + c2 * K) := by rw [hab1]
      _ = s * 1 := by rw [hc12]
      _ = s := mul_one s
  let w0 : ℚ × ℚ :=
    ((a : ℚ) + (c : ℚ) * (x.val : ℚ) / (m : ℚ), (b : ℚ) + (c : ℚ) * (y.val : ℚ) / (m : ℚ))
  have hLw0 : L w0 = (s : ℚ) := by
    dsimp [L, w0]
    have hm_ne : (m : ℚ) ≠ 0 := by positivity
    have hKq : (p : ℚ) * x.val + q * y.val = m * K := by exact_mod_cast hK_eq
    calc (p : ℚ) * ((a : ℚ) + c * x.val / m) + q * ((b : ℚ) + c * y.val / m)
        = (p * a + q * b : ℚ) + c * (p * x.val + q * y.val) / m := by ring
      _ = (p * a + q * b : ℚ) + c * (m * K) / m := by rw [hKq]
      _ = (p * a + q * b + K * c : ℚ) := by field_simp [hm_ne]
      _ = (s : ℚ) := by exact_mod_cast habc_eq
  -- Parametrize line L z = s via det(z - w0, Vmax - Vmin)
  let dir : ℚ × ℚ := (-(q : ℚ) / (m : ℚ), (p : ℚ) / (m : ℚ))
  let coord : ℚ × ℚ → ℚ := fun z =>
    -((z.1 - w0.1) * (Vmax.2 - Vmin.2) - (z.2 - w0.2) * (Vmax.1 - Vmin.1)) * (m : ℚ) / W
  have hcoord_eq : ∀ z : ℚ × ℚ, L z = (s : ℚ) →
      z.1 = w0.1 + coord z * dir.1 ∧ z.2 = w0.2 + coord z * dir.2 := by
    intro z hLz
    have hpq_z : (p : ℚ) * (z.1 - w0.1) + (q : ℚ) * (z.2 - w0.2) = 0 := by
      dsimp [L] at hLz hLw0; linarith
    have hW_def : (p : ℚ) * (Vmax.1 - Vmin.1) + (q : ℚ) * (Vmax.2 - Vmin.2) = W := by
      dsimp [W, L]; ring
    have hm_ne : (m : ℚ) ≠ 0 := by positivity
    have hW_ne : W ≠ 0 := ne_of_gt hW_pos
    constructor
    · dsimp [coord, dir]
      field_simp [hm_ne, hW_ne]
      rw [← hW_def]
      linear_combination (Vmax.1 - Vmin.1) * hpq_z
    · dsimp [coord, dir]
      field_simp [hm_ne, hW_ne]
      rw [← hW_def]
      linear_combination (Vmax.2 - Vmin.2) * hpq_z
  set lam1 : ℚ := coord P1
  set lam2 : ℚ := coord P2
  have hdiff_lam : |lam2 - lam1| > 1 := by
    have h1 : lam2 - lam1 = -((P2.1 - P1.1) * (Vmax.2 - Vmin.2) - (P2.2 - P1.2) * (Vmax.1 - Vmin.1)) *
        (m : ℚ) / W := by
      dsimp [lam1, lam2, coord]; ring
    rw [h1, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℚ) < m), abs_of_pos hW_pos]
    simpa [mul_comm (m : ℚ)] using hdelta_gt
  -- Pick integer j strictly between lam1 and lam2!
  have hj_ex : ∃ j : ℤ, (lam1 < (j : ℚ) ∧ (j : ℚ) < lam2) ∨ (lam2 < (j : ℚ) ∧ (j : ℚ) < lam1) := by
    rcases lt_or_gt_of_ne (show lam1 ≠ lam2 from fun h => by rw [h, sub_self, abs_zero] at hdiff_lam; linarith) with h12 | h21
    · rw [abs_of_pos (sub_pos.mpr h12)] at hdiff_lam
      refine ⟨⌊lam1⌋ + 1, Or.inl ⟨by push_cast; exact Int.lt_floor_add_one lam1, ?_⟩⟩
      have : (⌊lam1⌋ : ℚ) ≤ lam1 := Int.floor_le lam1
      push_cast; linarith
    · rw [abs_of_neg (sub_neg.mpr h21)] at hdiff_lam
      refine ⟨⌊lam2⌋ + 1, Or.inr ⟨by push_cast; exact Int.lt_floor_add_one lam2, ?_⟩⟩
      have : (⌊lam2⌋ : ℚ) ≤ lam2 := Int.floor_le lam2
      push_cast; linarith
  rcases hj_ex with ⟨j, hj⟩
  set θ : ℚ := ((j : ℚ) - lam1) / (lam2 - lam1)
  have hθ0 : 0 < θ := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hθ1 : θ < 1 := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_lt_iff_of_neg (by linarith)]; linarith
  have hP1_eq := hcoord_eq P1 hLP1
  have hP2_eq := hcoord_eq P2 hLP2
  let w : ℚ × ℚ := (w0.1 + (j : ℚ) * dir.1, w0.2 + (j : ℚ) * dir.2)
  have hw_seg : w.1 = (1 - θ) * P1.1 + θ * P2.1 ∧ w.2 = (1 - θ) * P1.2 + θ * P2.2 := by
    have hlam_ne : lam2 - lam1 ≠ 0 := fun h => by rw [h, abs_zero] at hdiff_lam; linarith
    have hseg_lin : ∀ a0 b0 l1 l2 jq : ℚ, l2 - l1 ≠ 0 →
        a0 + jq * b0 = (1 - (jq - l1) / (l2 - l1)) * (a0 + l1 * b0) +
          ((jq - l1) / (l2 - l1)) * (a0 + l2 * b0) := by
      intro a0 b0 l1 l2 jq hne; field_simp [hne]; ring
    constructor
    · rw [hP1_eq.1, hP2_eq.1]; exact hseg_lin w0.1 dir.1 lam1 lam2 j hlam_ne
    · rw [hP1_eq.2, hP2_eq.2]; exact hseg_lin w0.2 dir.2 lam1 lam2 j hlam_ne
  have hw_T1 := hseg θ hθ0 hθ1
  rw [← hw_seg.1, ← hw_seg.2] at hw_T1
  rcases hw_T1 with ⟨hw1_pos, hw1_half, hw2_half, hw2_lt1, hw_diff⟩
  have hbez_xy := bezout_xy m x.val y.val hgcd
  rcases hbez_xy with ⟨α, β, hαβ⟩
  set t₀ : ℤ := β * p - α * q
  set t_int : ℤ := c + j * t₀
  set a_int : ℤ := m * a + c * x.val - j * q
  set b_int : ℤ := m * b + c * y.val + j * p
  have ha_mod : (a_int : ZMod m) = (t_int : ZMod m) * x := by
    have hdiff : (m : ℤ) ∣ t_int * (x.val : ℤ) - a_int := by
      have h1 : (m : ℤ) ∣ 1 - (α * (x.val : ℤ) + β * (y.val : ℤ)) :=
        Int.modEq_iff_dvd.mp hαβ
      rcases h1 with ⟨γ, hγ⟩
      refine ⟨j * (β * K + q * γ) - a, ?_⟩
      have hq_sub : q * (1 - (α * x.val + β * y.val)) = q * (m * γ) := by rw [hγ]
      calc t_int * x.val - a_int
          = j * (β * (p * x.val) - α * q * x.val + q) - m * a := by
              dsimp [t_int, t₀, a_int]; ring
        _ = j * (β * (m * K - q * y.val) - α * q * x.val + q) - m * a := by
              have : p * (x.val : ℤ) = m * K - q * y.val := by linarith
              rw [this]
        _ = j * (β * m * K + q * (1 - (α * x.val + β * y.val))) - m * a := by ring
        _ = j * (β * m * K + q * (m * γ)) - m * a := by rw [hq_sub]
        _ = m * (j * (β * K + q * γ) - a) := by ring
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdiff
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    exact (sub_eq_zero.mp h0).symm
  have hb_mod : (b_int : ZMod m) = (t_int : ZMod m) * y := by
    have hdiff : (m : ℤ) ∣ t_int * (y.val : ℤ) - b_int := by
      have h1 : (m : ℤ) ∣ 1 - (α * (x.val : ℤ) + β * (y.val : ℤ)) :=
        Int.modEq_iff_dvd.mp hαβ
      rcases h1 with ⟨γ, hγ⟩
      refine ⟨-j * (α * K + p * γ) - b, ?_⟩
      have hp_sub : p * (1 - (α * x.val + β * y.val)) = p * (m * γ) := by rw [hγ]
      calc t_int * y.val - b_int
          = j * (β * p * y.val - α * (q * y.val) - p) - m * b := by
              dsimp [t_int, t₀, b_int]; ring
        _ = j * (β * p * y.val - α * (m * K - p * x.val) - p) - m * b := by
              have : q * (y.val : ℤ) = m * K - p * x.val := by linarith
              rw [this]
        _ = j * (-α * m * K - p * (1 - (α * x.val + β * y.val))) - m * b := by ring
        _ = j * (-α * m * K - p * (m * γ)) - m * b := by rw [hp_sub]
        _ = m * (-j * (α * K + p * γ) - b) := by ring
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdiff
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    exact (sub_eq_zero.mp h0).symm
  have hm_q_pos : (0 : ℚ) < m := by positivity
  have ha_q : (a_int : ℚ) = (m : ℚ) * w.1 := by
    calc (a_int : ℚ) = (m : ℚ) * a + c * x.val - j * q := by dsimp [a_int]; push_cast; ring
      _ = (m : ℚ) * w.1 := by dsimp [w, w0, dir]; field_simp [show (m : ℚ) ≠ 0 by positivity]; ring
  have hb_q : (b_int : ℚ) = (m : ℚ) * w.2 := by
    calc (b_int : ℚ) = (m : ℚ) * b + c * y.val + j * p := by dsimp [b_int]; push_cast; ring
      _ = (m : ℚ) * w.2 := by dsimp [w, w0, dir]; field_simp [show (m : ℚ) ≠ 0 by positivity]
  have ha_bounds : 0 < a_int ∧ 2 * a_int < m := by
    have h1 : (0 : ℚ) < a_int := by rw [ha_q]; exact mul_pos hm_q_pos hw1_pos
    have h2 : (2 : ℚ) * a_int < m := by
      have := mul_lt_mul_of_pos_left hw1_half hm_q_pos
      rw [← ha_q] at this; linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hb_bounds : a_int < b_int ∧ 2 * (b_int - a_int) < m ∧ 2 * (m - b_int) < m := by
    have h1 : (a_int : ℚ) < b_int := by
      have : w.1 < w.2 := by linarith
      rw [ha_q, hb_q]; exact mul_lt_mul_of_pos_left this hm_q_pos
    have h2 : (2 : ℚ) * (b_int - a_int) < m := by
      have := mul_lt_mul_of_pos_left hw_diff hm_q_pos
      have : (b_int : ℚ) - a_int = (m : ℚ) * (w.2 - w.1) := by rw [ha_q, hb_q]; ring
      linarith
    have h3 : (2 : ℚ) * (m - b_int) < m := by
      have := mul_lt_mul_of_pos_left hw2_half hm_q_pos
      rw [← hb_q] at this; linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  set a_nat : ℕ := a_int.toNat
  set b_nat : ℕ := b_int.toNat
  set t_nat : ℕ := (t_int % (m : ℤ)).toNat
  have ht_cast : (t_nat : ZMod m) = (t_int : ZMod m) := by
    have hnn : 0 ≤ t_int % (m : ℤ) := Int.emod_nonneg t_int (by omega)
    rw [← Int.cast_natCast (R := ZMod m), Int.toNat_of_nonneg hnn]
    exact ZMod.intCast_mod t_int m
  refine ⟨t_nat, a_nat, b_nat, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
  · have : (a_nat : ZMod m) = (t_nat : ZMod m) * x := by
      rw [ht_cast, ← ha_mod, ← Int.cast_natCast (R := ZMod m), Int.toNat_of_nonneg (by omega)]
    rw [this]; simp
  · have : (b_nat : ZMod m) = (t_nat : ZMod m) * y := by
      rw [ht_cast, ← hb_mod, ← Int.cast_natCast (R := ZMod m), Int.toNat_of_nonneg (by omega)]
    rw [this]; simp

/-! ### Part 3B: Small relation cases and full 3-element lemma -/

private lemma gcd_perm_sub {m : ℕ} [NeZero m] {x y u v w : ZMod m}
    (hperm : ({u, v, w} : Finset (ZMod m)) = ({0, x, y} : Finset (ZMod m)))
    (hgcd : Nat.gcd m (Nat.gcd x.val y.val) = 1) :
    Nat.gcd m (Nat.gcd (u - w).val (v - w).val) = 1 := by
  set d := Nat.gcd m (Nat.gcd (u - w).val (v - w).val)
  have hd_m : d ∣ m := Nat.gcd_dvd_left _ _
  have hd_uw : d ∣ (u - w).val := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hd_vw : d ∣ (v - w).val := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hmod : ∀ a b : ZMod m, d ∣ (a - b).val → (a.val : ℤ) ≡ (b.val : ℤ) [ZMOD (d : ℤ)] := by
    intro a b hab
    have hm_dvd : (m : ℤ) ∣ ((a - b).val : ℤ) - ((a.val : ℤ) - (b.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hd_sub : (d : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) := by
      have hd1 : (d : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hd_m
      have hd2 : (d : ℤ) ∣ ((a - b).val : ℤ) := Int.ofNat_dvd.mpr hab
      rcases dvd_trans hd1 hm_dvd with ⟨k, hk⟩
      rcases hd2 with ⟨l, hl⟩
      exact ⟨l - k, by linarith⟩
    exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hd_sub)
  have huw := hmod u w hd_uw
  have hvw := hmod v w hd_vw
  have hall_eq : ∀ z : ZMod m, z ∈ ({0, x, y} : Finset (ZMod m)) →
      (z.val : ℤ) ≡ (w.val : ℤ) [ZMOD (d : ℤ)] := by
    intro z hz
    rw [← hperm] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact huw
    · exact hvw
    · rfl
  have h0w : ((0 : ZMod m).val : ℤ) ≡ (w.val : ℤ) [ZMOD (d : ℤ)] := hall_eq 0 (by simp)
  have hx0 : d ∣ x.val := by
    have h1 := (hall_eq x (by simp)).trans h0w.symm
    rw [ZMod.val_zero, Int.natCast_zero, Int.modEq_zero_iff_dvd] at h1
    exact Int.ofNat_dvd.mp h1
  have hy0 : d ∣ y.val := by
    have h1 := (hall_eq y (by simp)).trans h0w.symm
    rw [ZMod.val_zero, Int.natCast_zero, Int.modEq_zero_iff_dvd] at h1
    exact Int.ofNat_dvd.mp h1
  exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hd_m (Nat.dvd_gcd hx0 hy0))

private lemma solve_mod_mul {m a b : ℕ} (hm : 0 < m) (hcop : Nat.gcd m a = 1) :
    ∃ t : ℕ, (t : ZMod m) * (a : ZMod m) = (b : ZMod m) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hcop' : Nat.Coprime a m := Nat.coprime_comm.mpr hcop
  let invA : (ZMod m)ˣ := (ZMod.unitOfCoprime a hcop')⁻¹
  let t : ZMod m := (b : ZMod m) * (invA : ZMod m)
  refine ⟨t.val, ?_⟩
  rw [ZMod.natCast_zmod_val]
  calc t * (a : ZMod m)
      = (b : ZMod m) * ((invA : ZMod m) * (a : ZMod m)) := by dsimp [t]; ring
    _ = (b : ZMod m) * ((invA : ZMod m) * ((ZMod.unitOfCoprime a hcop' : (ZMod m)ˣ) : ZMod m)) := by
          rw [ZMod.coe_unitOfCoprime]
    _ = (b : ZMod m) * (((invA * ZMod.unitOfCoprime a hcop' : (ZMod m)ˣ) : ZMod m)) := by
          push_cast; rfl
    _ = (b : ZMod m) := by simp [invA]

private lemma case_1_1 {m : ℕ} (hm5 : 5 ≤ m) (u v : ZMod m)
    (hsum : u + v = 0) (hgcd : Nat.gcd m (Nat.gcd u.val v.val) = 1) :
    ∃ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * u, (t : ZMod m) * v} : Finset (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  have hcop_u : Nat.gcd m u.val = 1 := by
    set d := Nat.gcd m u.val
    have hdm : d ∣ m := Nat.gcd_dvd_left _ _
    have hdu : d ∣ u.val := Nat.gcd_dvd_right _ _
    have hdv : d ∣ v.val := by
      have hdvd_sum : (m : ℤ) ∣ (u.val : ℤ) + (v.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum]
      rcases dvd_trans (Int.ofNat_dvd.mpr hdm) hdvd_sum with ⟨k, hk⟩
      rcases Int.ofNat_dvd.mpr hdu with ⟨l, hl⟩
      exact Int.ofNat_dvd.mp ⟨k - l, by linarith⟩
    exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hdm (Nat.dvd_gcd hdu hdv))
  set a := (m - 1) / 2
  rcases solve_mod_mul (by omega : 0 < m) hcop_u (b := a) with ⟨t, ht⟩
  have htu : (t : ZMod m) * u = (a : ZMod m) := by
    rwa [ZMod.natCast_zmod_val] at ht
  have htv : (t : ZMod m) * v = ((m - a : ℕ) : ZMod m) := by
    have hv : v = -u := eq_neg_of_add_eq_zero_right hsum
    rw [hv, mul_neg, htu, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  refine ⟨t, a, m - a, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
  · rw [htu]; simp
  · rw [htv]; simp

private lemma case_3_0 {m : ℕ} (hm5 : 5 ≤ m) (hm6 : m ≠ 6) (u v : ZMod m)
    (hu0 : u ≠ 0) (h3u : 3 * u = 0) (hgcd : Nat.gcd m (Nat.gcd u.val v.val) = 1) :
    ∃ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * u, (t : ZMod m) * v} : Finset (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  have hdvd3 : m ∣ 3 * u.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, h3u]
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h => hu0 (ZMod.val_injective m (by simpa using h))
  have hu_lt : u.val < m := ZMod.val_lt u
  have h3_dvd_m : 3 ∣ m := by
    rcases hdvd3 with ⟨q, hq⟩
    have hq_lo : 1 ≤ q := by nlinarith
    have hq_hi : q ≤ 2 := by nlinarith
    interval_cases q
    · exact ⟨u.val, by omega⟩
    · exact ⟨u.val / 2, by omega⟩
  rcases h3_dvd_m with ⟨r, rfl⟩
  have hr3 : 3 ≤ r := by omega
  have hu_eq : u.val = r ∨ u.val = 2 * r := by
    rcases hdvd3 with ⟨q, hq⟩
    have hq_lo : 1 ≤ q := by nlinarith
    have hq_hi : q ≤ 2 := by nlinarith
    interval_cases q
    · left; omega
    · right; omega
  have hcop_rv : Nat.gcd r v.val = 1 := by
    set d := Nat.gcd r v.val
    have hdr : d ∣ r := Nat.gcd_dvd_left _ _
    have hdv : d ∣ v.val := Nat.gcd_dvd_right _ _
    have hdu : d ∣ u.val := by
      rcases hu_eq with h | h
      · rwa [h]
      · rw [h]; exact dvd_mul_of_dvd_right hdr 2
    exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right hdr 3) (Nat.dvd_gcd hdu hdv))
  set c : ℕ := if u.val = r then 1 else 2
  have hcu : (c : ZMod (3 * r)) * u = (r : ZMod (3 * r)) := by
    rcases hu_eq with hu1 | hu2
    · simp only [c, hu1, ↓reduceIte, Nat.cast_one, one_mul]
      have : (u.val : ZMod (3 * r)) = (r : ZMod (3 * r)) := by rw [hu1]
      rwa [ZMod.natCast_zmod_val] at this
    · have hne : u.val ≠ r := by omega
      simp only [c, hne, ↓reduceIte]
      have h1 : ((2 : ℕ) : ZMod (3 * r)) * u = ((2 * u.val : ℕ) : ZMod (3 * r)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, hu2, show 2 * (2 * r) = 3 * r + r by ring, Nat.cast_add, ZMod.natCast_self, zero_add]
  set A : ℕ := 3 * r / 2 + 1
  set B : ℕ := A + (3 - A % 3 + c * v.val) % 3
  have hB_lo : A ≤ B := Nat.le_add_right _ _
  have hB_hi : B ≤ A + 2 := by
    have : (3 - A % 3 + c * v.val) % 3 < 3 := Nat.mod_lt _ (by omega)
    omega
  have h3_dvd_diff : (3 : ℤ) ∣ (B : ℤ) - (c * v.val : ℤ) := by
    have hmod_lt : A % 3 < 3 := Nat.mod_lt _ (by omega)
    exact Int.dvd_of_emod_eq_zero (by dsimp [B]; omega)
  set Δ : ℤ := ((B : ℤ) - (c * v.val : ℤ)) / 3
  have hΔ_eq : (B : ℤ) - (c * v.val : ℤ) = 3 * Δ := (Int.mul_ediv_cancel' h3_dvd_diff).symm
  have hr_pos : 0 < r := by omega
  have hne_r : NeZero r := ⟨by omega⟩
  set Δ_nat : ℕ := (Δ % (r : ℤ)).toNat
  have hΔ_cast : (Δ_nat : ZMod r) = (Δ : ZMod r) := by
    have hnn : 0 ≤ Δ % (r : ℤ) := Int.emod_nonneg Δ (by omega)
    rw [← Int.cast_natCast (R := ZMod r), Int.toNat_of_nonneg hnn]
    exact ZMod.intCast_mod Δ r
  rcases solve_mod_mul hr_pos hcop_rv (b := Δ_nat) with ⟨j, hj⟩
  have hj_mod : (r : ℤ) ∣ (j : ℤ) * (v.val : ℤ) - Δ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hj, hΔ_cast, sub_self]
  set t : ℕ := c + 3 * j
  have htu : (t : ZMod (3 * r)) * u = (r : ZMod (3 * r)) := by
    calc (t : ZMod (3 * r)) * u = (c : ZMod (3 * r)) * u + (j : ZMod (3 * r)) * (3 * u) := by
          dsimp [t]; push_cast; ring
      _ = (r : ZMod (3 * r)) + 0 := by rw [hcu, h3u, mul_zero]
      _ = (r : ZMod (3 * r)) := add_zero _
  have htv : (t : ZMod (3 * r)) * v = (B : ZMod (3 * r)) := by
    have hdvd_m : ((3 * r : ℕ) : ℤ) ∣ (t : ℤ) * (v.val : ℤ) - (B : ℤ) := by
      rcases hj_mod with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc (t : ℤ) * (v.val : ℤ) - (B : ℤ)
          = (c : ℤ) * v.val + 3 * ((j : ℤ) * v.val) - B := by dsimp [t]; push_cast; ring
        _ = (c : ℤ) * v.val + 3 * (Δ + (r : ℤ) * k) - B := by
              have : (j : ℤ) * v.val = Δ + r * k := by linarith
              rw [this]
        _ = ((3 * r : ℕ) : ℤ) * k := by push_cast; linarith
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 * r)).mpr hdvd_m
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    exact sub_eq_zero.mp h0
  refine ⟨t, r, B, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
  · rw [htu]; simp
  · rw [htv]; simp

private lemma case_4_0 {m : ℕ} (hm5 : 5 ≤ m) (hm8 : m ≠ 8) (hm12 : m ≠ 12) (u v : ZMod m)
    (h2u : 2 * u ≠ 0) (h4u : 4 * u = 0) (hgcd : Nat.gcd m (Nat.gcd u.val v.val) = 1) :
    ∃ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * u, (t : ZMod m) * v} : Finset (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  have hdvd4 : m ∣ 4 * u.val := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val, h4u]
  have hndvd2 : ¬ m ∣ 2 * u.val := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact h2u
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h => h2u (by
    rw [← ZMod.natCast_zmod_val u, h]; simp)
  have hu_lt : u.val < m := ZMod.val_lt u
  have h4_dvd_m : 4 ∣ m := by
    rcases hdvd4 with ⟨q, hq⟩
    have hq_lo : 1 ≤ q := by nlinarith
    have hq_hi : q ≤ 3 := by nlinarith
    interval_cases q
    · exact ⟨u.val, by omega⟩
    · exfalso; apply hndvd2; exact ⟨1, by omega⟩
    · exact ⟨u.val / 3, by omega⟩
  rcases h4_dvd_m with ⟨r, rfl⟩
  have hr4 : 4 ≤ r := by omega
  have hu_eq : u.val = r ∨ u.val = 3 * r := by
    rcases hdvd4 with ⟨q, hq⟩
    have hq_lo : 1 ≤ q := by nlinarith
    have hq_hi : q ≤ 3 := by nlinarith
    interval_cases q
    · left; omega
    · exfalso; apply hndvd2; exact ⟨1, by omega⟩
    · right; omega
  have hcop_rv : Nat.gcd r v.val = 1 := by
    set d := Nat.gcd r v.val
    have hdr : d ∣ r := Nat.gcd_dvd_left _ _
    have hdv : d ∣ v.val := Nat.gcd_dvd_right _ _
    have hdu : d ∣ u.val := by
      rcases hu_eq with h | h
      · rwa [h]
      · rw [h]; exact dvd_mul_of_dvd_right hdr 3
    exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right hdr 4) (Nat.dvd_gcd hdu hdv))
  set c : ℕ := if u.val = r then 1 else 3
  have hcu : (c : ZMod (4 * r)) * u = (r : ZMod (4 * r)) := by
    rcases hu_eq with hu1 | hu3
    · simp only [c, hu1, ↓reduceIte, Nat.cast_one, one_mul]
      have : (u.val : ZMod (4 * r)) = (r : ZMod (4 * r)) := by rw [hu1]
      rwa [ZMod.natCast_zmod_val] at this
    · have hne : u.val ≠ r := by omega
      simp only [c, hne, ↓reduceIte]
      have h1 : ((3 : ℕ) : ZMod (4 * r)) * u = ((3 * u.val : ℕ) : ZMod (4 * r)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, hu3, show 3 * (3 * r) = 2 * (4 * r) + r by ring, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self]
      ring
  set B : ℕ := if r = 4 then (if (c * v.val) % 4 = 1 then 9 else 11)
    else (2 * r + 1) + (4 - (2 * r + 1) % 4 + c * v.val) % 4
  have hB_bounds : 2 * r < B ∧ B < 3 * r := by
    by_cases hr_eq4 : r = 4
    · subst hr_eq4; simp only [B, ↓reduceIte]; split_ifs <;> omega
    · have hr5 : 5 ≤ r := by omega
      simp only [B, hr_eq4, ↓reduceIte]
      have : (4 - (2 * r + 1) % 4 + c * v.val) % 4 < 4 := Nat.mod_lt _ (by omega)
      omega
  have h4_dvd_diff : (4 : ℤ) ∣ (B : ℤ) - (c * v.val : ℤ) := by
    by_cases hr_eq4 : r = 4
    · subst hr_eq4
      have hcop4 : Nat.gcd 4 v.val = 1 := hcop_rv
      have hv_odd : v.val % 2 = 1 := by
        by_contra hev
        have h2v : 2 ∣ v.val := Nat.dvd_of_mod_eq_zero (by omega)
        have h24 : 2 ∣ 4 := by decide
        have := Nat.dvd_gcd h24 h2v
        rw [hcop4] at this; omega
      have hc_eq : c = 1 ∨ c = 3 := by dsimp [c]; split_ifs <;> omega
      have hcv_odd : (c * v.val) % 2 = 1 := by
        rcases hc_eq with hc1 | hc3
        · simp [hc1, Nat.mul_mod, hv_odd]
        · simp [hc3, Nat.mul_mod, hv_odd]
      simp only [B, ↓reduceIte]
      split_ifs with h1
      · exact Int.dvd_of_emod_eq_zero (by omega)
      · exact Int.dvd_of_emod_eq_zero (by omega)
    · simp only [B, hr_eq4, ↓reduceIte]
      have hm4 : (2 * r + 1) % 4 < 4 := Nat.mod_lt _ (by omega)
      exact Int.dvd_of_emod_eq_zero (by omega)
  set Δ : ℤ := ((B : ℤ) - (c * v.val : ℤ)) / 4
  have hΔ_eq : (B : ℤ) - (c * v.val : ℤ) = 4 * Δ := (Int.mul_ediv_cancel' h4_dvd_diff).symm
  have hr_pos : 0 < r := by omega
  have hne_r : NeZero r := ⟨by omega⟩
  set Δ_nat : ℕ := (Δ % (r : ℤ)).toNat
  have hΔ_cast : (Δ_nat : ZMod r) = (Δ : ZMod r) := by
    have hnn : 0 ≤ Δ % (r : ℤ) := Int.emod_nonneg Δ (by omega)
    rw [← Int.cast_natCast (R := ZMod r), Int.toNat_of_nonneg hnn]
    exact ZMod.intCast_mod Δ r
  rcases solve_mod_mul hr_pos hcop_rv (b := Δ_nat) with ⟨j, hj⟩
  have hj_mod : (r : ℤ) ∣ (j : ℤ) * (v.val : ℤ) - Δ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hj, hΔ_cast, sub_self]
  set t : ℕ := c + 4 * j
  have htu : (t : ZMod (4 * r)) * u = (r : ZMod (4 * r)) := by
    calc (t : ZMod (4 * r)) * u = (c : ZMod (4 * r)) * u + (j : ZMod (4 * r)) * (4 * u) := by
          dsimp [t]; push_cast; ring
      _ = (r : ZMod (4 * r)) + 0 := by rw [hcu, h4u, mul_zero]
      _ = (r : ZMod (4 * r)) := add_zero _
  have htv : (t : ZMod (4 * r)) * v = (B : ZMod (4 * r)) := by
    have hdvd_m : ((4 * r : ℕ) : ℤ) ∣ (t : ℤ) * (v.val : ℤ) - (B : ℤ) := by
      rcases hj_mod with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc (t : ℤ) * (v.val : ℤ) - (B : ℤ)
          = (c : ℤ) * v.val + 4 * ((j : ℤ) * v.val) - B := by dsimp [t]; push_cast; ring
        _ = (c : ℤ) * v.val + 4 * (Δ + (r : ℤ) * k) - B := by
              have : (j : ℤ) * v.val = Δ + r * k := by linarith
              rw [this]
        _ = ((4 * r : ℕ) : ℤ) * k := by push_cast; linarith
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * r)).mpr hdvd_m
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    exact sub_eq_zero.mp h0
  refine ⟨t, r, B, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
  · rw [htu]; simp
  · rw [htv]; simp

private lemma case_2_1 {m : ℕ} (hm5 : 5 ≤ m) (hm6 : m ≠ 6) (hm7 : m ≠ 7) (hm8 : m ≠ 8) (hm12 : m ≠ 12)
    (z : ZMod m) (hcop : Nat.gcd m z.val = 1) :
    ∃ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * z, (t : ZMod m) * (3 * z)} : Finset (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  have hm_cases : m = 5 ∨ (m = 9 ∨ m = 10 ∨ m = 11) ∨ 13 ≤ m := by omega
  rcases hm_cases with rfl | (rfl | rfl | rfl) | hm13
  · rcases solve_mod_mul (by omega : 0 < 5) hcop (b := 1) with ⟨t, ht⟩
    have htz : (t : ZMod 5) * z = 1 := by rwa [ZMod.natCast_zmod_val] at ht
    refine ⟨t, 1, 3, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
    · rw [htz]; simp
    · rw [show (t : ZMod 5) * (3 * z) = 3 * ((t : ZMod 5) * z) by ring, htz]; simp
  · rcases solve_mod_mul (by omega : 0 < 9) hcop (b := 2) with ⟨t, ht⟩
    have htz : (t : ZMod 9) * z = 2 := by rwa [ZMod.natCast_zmod_val] at ht
    refine ⟨t, 2, 6, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
    · rw [htz]; simp
    · rw [show (t : ZMod 9) * (3 * z) = 3 * ((t : ZMod 9) * z) by ring, htz]
      rw [show (3 : ZMod 9) * 2 = 6 by decide]; simp
  · rcases solve_mod_mul (by omega : 0 < 10) hcop (b := 2) with ⟨t, ht⟩
    have htz : (t : ZMod 10) * z = 2 := by rwa [ZMod.natCast_zmod_val] at ht
    refine ⟨t, 2, 6, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
    · rw [htz]; simp
    · rw [show (t : ZMod 10) * (3 * z) = 3 * ((t : ZMod 10) * z) by ring, htz]
      rw [show (3 : ZMod 10) * 2 = 6 by decide]; simp
  · rcases solve_mod_mul (by omega : 0 < 11) hcop (b := 2) with ⟨t, ht⟩
    have htz : (t : ZMod 11) * z = 2 := by rwa [ZMod.natCast_zmod_val] at ht
    refine ⟨t, 2, 6, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
    · rw [htz]; simp
    · rw [show (t : ZMod 11) * (3 * z) = 3 * ((t : ZMod 11) * z) by ring, htz]
      rw [show (3 : ZMod 11) * 2 = 6 by decide]; simp
  · set a := (m - 1) / 4
    rcases solve_mod_mul (by omega : 0 < m) hcop (b := a) with ⟨t, ht⟩
    have htz : (t : ZMod m) * z = (a : ZMod m) := by rwa [ZMod.natCast_zmod_val] at ht
    refine ⟨t, a, 3 * a, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
    · rw [htz]; simp
    · rw [show (t : ZMod m) * (3 * z) = 3 * ((t : ZMod m) * z) by ring, htz]
      push_cast; simp

private lemma case_3_1 {m : ℕ} (hm5 : 5 ≤ m) (hm6 : m ≠ 6) (hm7 : m ≠ 7) (hm8 : m ≠ 8) (hm12 : m ≠ 12)
    (z : ZMod m) (hcop : Nat.gcd m z.val = 1) :
    ∃ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * z, (t : ZMod m) * (4 * z)} : Finset (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  by_cases hm5_eq : m = 5
  · subst hm5_eq
    rcases solve_mod_mul (by omega : 0 < 5) hcop (b := 2) with ⟨t, ht⟩
    have htz : (t : ZMod 5) * z = 2 := by rwa [ZMod.natCast_zmod_val] at ht
    refine ⟨t, 2, 3, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
    · rw [htz]; simp
    · rw [show (t : ZMod 5) * (4 * z) = 4 * ((t : ZMod 5) * z) by ring, htz]
      rw [show (4 : ZMod 5) * 2 = 3 by decide]; simp
  · have hm9 : 9 ≤ m := by omega
    set a := (m - 1) / 2
    set b := 4 * a - m
    rcases solve_mod_mul (by omega : 0 < m) hcop (b := a) with ⟨t, ht⟩
    have htz : (t : ZMod m) * z = (a : ZMod m) := by rwa [ZMod.natCast_zmod_val] at ht
    refine ⟨t, a, b, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
    · rw [htz]; simp
    · have hb_cast : (b : ZMod m) = (4 : ZMod m) * (a : ZMod m) := by
        dsimp [b]
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero]
        push_cast; rfl
      rw [show (t : ZMod m) * (4 * z) = 4 * ((t : ZMod m) * z) by ring, htz, ← hb_cast]
      simp

private lemma case_2_2 {m : ℕ} (hm5 : 5 ≤ m) (hm6 : m ≠ 6) (hm8 : m ≠ 8) (hm12 : m ≠ 12)
    (u v : ZMod m) (h2sum : 2 * (u + v) = 0) (hgcd : Nat.gcd m (Nat.gcd u.val v.val) = 1) :
    ∃ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * u, (t : ZMod m) * v} : Finset (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  by_cases hsum : u + v = 0
  · exact case_1_1 hm5 u v hsum hgcd
  · have hdvd2 : m ∣ 2 * (u + v).val := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val, h2sum]
    have huv_pos : 0 < (u + v).val := Nat.pos_of_ne_zero fun h => hsum (ZMod.val_injective m (by simpa using h))
    have huv_lt : (u + v).val < m := ZMod.val_lt (u + v)
    have h2_dvd_m : 2 ∣ m := by
      rcases hdvd2 with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      exact ⟨(u + v).val, by omega⟩
    rcases h2_dvd_m with ⟨r, rfl⟩
    have hr5 : 5 ≤ r := by omega
    have huv_eq : (u + v).val = r := by
      rcases hdvd2 with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      omega
    have hcop_ru : Nat.gcd r u.val = 1 := by
      set d := Nat.gcd r u.val
      have hdr : d ∣ r := Nat.gcd_dvd_left _ _
      have hdu : d ∣ u.val := Nat.gcd_dvd_right _ _
      have hdv : d ∣ v.val := by
        have hdvd_sum : ((2 * r : ℕ) : ℤ) ∣ (u.val : ℤ) + (v.val : ℤ) - (r : ℤ) := by
          have hr_uv : (r : ZMod (2 * r)) = u + v := by
            calc (r : ZMod (2 * r)) = ((u + v).val : ZMod (2 * r)) := by congr 1; exact huv_eq.symm
              _ = u + v := ZMod.natCast_zmod_val _
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hr_uv, sub_self]
        rcases dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hdr 2)) hdvd_sum with ⟨k, hk⟩
        rcases Int.ofNat_dvd.mpr hdr with ⟨l1, hl1⟩
        rcases Int.ofNat_dvd.mpr hdu with ⟨l2, hl2⟩
        exact Int.ofNat_dvd.mp ⟨k + l1 - l2, by linarith⟩
      exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right hdr 2) (Nat.dvd_gcd hdu hdv))
    set a_half := (r - 1) / 2
    rcases solve_mod_mul (by omega : 0 < r) hcop_ru (b := a_half) with ⟨j, hj⟩
    have hj_dvd : (r : ℤ) ∣ (j : ℤ) * (u.val : ℤ) - (a_half : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hj, sub_self]
    set t : ℕ := 2 * j
    set a : ℕ := 2 * a_half
    set b : ℕ := 2 * r - a
    have htu : (t : ZMod (2 * r)) * u = (a : ZMod (2 * r)) := by
      have hdvd_m : ((2 * r : ℕ) : ℤ) ∣ (t : ℤ) * (u.val : ℤ) - (a : ℤ) := by
        rcases hj_dvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc (t : ℤ) * (u.val : ℤ) - (a : ℤ)
            = 2 * ((j : ℤ) * u.val - a_half) := by dsimp [t, a]; push_cast; ring
          _ = 2 * (r * k) := by rw [hk]
          _ = ((2 * r : ℕ) : ℤ) * k := by push_cast; ring
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * r)).mpr hdvd_m
      push_cast at h0
      rw [ZMod.natCast_zmod_val] at h0
      exact sub_eq_zero.mp h0
    have htv : (t : ZMod (2 * r)) * v = (b : ZMod (2 * r)) := by
      have h2v : (2 : ZMod (2 * r)) * v = -(2 : ZMod (2 * r)) * u := by
        linear_combination h2sum
      calc (t : ZMod (2 * r)) * v = (j : ZMod (2 * r)) * ((2 : ZMod (2 * r)) * v) := by
            dsimp [t]; push_cast; ring
        _ = (j : ZMod (2 * r)) * (-(2 : ZMod (2 * r)) * u) := by rw [h2v]
        _ = -((t : ZMod (2 * r)) * u) := by dsimp [t]; push_cast; ring
        _ = -(a : ZMod (2 * r)) := by rw [htu]
        _ = (b : ZMod (2 * r)) := by
            dsimp [b]; rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    refine ⟨t, a, b, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩
    · rw [htu]; simp
    · rw [htv]; simp

private lemma norm_two_nonneg {m : ℕ} [NeZero m] {x y : ZMod m}
    {d0 d1 d2 : ℤ} {s0 s1 s2 : ZMod m}
    (hsum : d0 + d1 + d2 = 0) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hsum4 : d0 + d1 ≤ 4) (hnz : 1 ≤ d0 + d1)
    (hset : ({s0, s1, s2} : Finset (ZMod m)) = ({0, x, y} : Finset (ZMod m)))
    (hs01 : s0 ≠ s1) (hs02 : s0 ≠ s2) (hs12 : s1 ≠ s2)
    (hmod : (d0 : ZMod m) * s0 + (d1 : ZMod m) * s1 + (d2 : ZMod m) * s2 = 0) :
    ∃ a0 a1 : ℤ, ∃ u v w : ZMod m,
      a1 ≥ 0 ∧ a0 ≥ a1 ∧ 1 ≤ a0 ∧ a0 + a1 ≤ 4 ∧
      ({u, v, w} : Finset (ZMod m)) = ({0, x, y} : Finset (ZMod m)) ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (a0 : ZMod m) * (u - w) + (a1 : ZMod m) * (v - w) = 0 := by
  have hrel' : (d0 : ZMod m) * (s0 - s2) + (d1 : ZMod m) * (s1 - s2) = 0 := by
    have hd2 : (d2 : ZMod m) = -((d0 : ZMod m) + (d1 : ZMod m)) := by
      have : d2 = -(d0 + d1) := by omega
      rw [this]; push_cast; ring
    rw [hd2] at hmod
    linear_combination hmod
  rcases le_total d1 d0 with h10 | h01
  · refine ⟨d0, d1, s0, s1, s2, hd1, h10, by omega, hsum4, hset, hs01, hs02, hs12, hrel'⟩
  · refine ⟨d1, d0, s1, s0, s2, hd0, h01, by omega, by omega, ?_, hs01.symm, hs12, hs02, ?_⟩
    · rw [← hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · linear_combination hrel'

private lemma normalize_small_rel {m : ℕ} [NeZero m] {x y : ZMod m}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (p q : ℤ) (hpq_ne : p ≠ 0 ∨ q ≠ 0)
    (hp_bd : |p| ≤ 4) (hq_bd : |q| ≤ 4) (hpq_bd : |p + q| ≤ 4)
    (hm_rel : (p : ZMod m) * x + (q : ZMod m) * y = 0) :
    ∃ a0 a1 : ℤ, ∃ u v w : ZMod m,
      a1 ≥ 0 ∧ a0 ≥ a1 ∧ 1 ≤ a0 ∧ a0 + a1 ≤ 4 ∧
      ({u, v, w} : Finset (ZMod m)) = ({0, x, y} : Finset (ZMod m)) ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (a0 : ZMod m) * (u - w) + (a1 : ZMod m) * (v - w) = 0 := by
  set c0 : ℤ := -(p + q)
  have hc0_abs : |c0| ≤ 4 := by dsimp [c0]; rw [abs_neg]; exact hpq_bd
  have hmod0 : (c0 : ZMod m) * 0 + (p : ZMod m) * x + (q : ZMod m) * y = 0 := by
    simpa using hm_rel
  have hbd0 := abs_le.mp hc0_abs
  have hbdp := abs_le.mp hp_bd
  have hbdq := abs_le.mp hq_bd
  have h_six : (0 ≤ c0 ∧ 0 ≤ p) ∨ (0 ≤ c0 ∧ 0 ≤ q) ∨ (0 ≤ p ∧ 0 ≤ q) ∨
      (0 ≤ -c0 ∧ 0 ≤ -p) ∨ (0 ≤ -c0 ∧ 0 ≤ -q) ∨ (0 ≤ -p ∧ 0 ≤ -q) := by omega
  rcases h_six with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact norm_two_nonneg (by dsimp [c0]; ring) h1 h2 (by omega) (by rcases hpq_ne with h | h <;> omega)
      rfl hx0.symm hy0.symm hxy hmod0
  · refine norm_two_nonneg (d0 := c0) (d1 := q) (d2 := p) (s0 := 0) (s1 := y) (s2 := x)
      (by dsimp [c0]; ring) h1 h2 (by omega) (by rcases hpq_ne with h | h <;> omega) ?_ hy0.symm hx0.symm hxy.symm ?_
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · linear_combination hmod0
  · refine norm_two_nonneg (d0 := p) (d1 := q) (d2 := c0) (s0 := x) (s1 := y) (s2 := 0)
      (by dsimp [c0]; ring) h1 h2 (by omega) (by rcases hpq_ne with h | h <;> omega) ?_ hxy hx0 hy0 ?_
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · linear_combination hmod0
  · refine norm_two_nonneg (d0 := -c0) (d1 := -p) (d2 := -q) (s0 := 0) (s1 := x) (s2 := y)
      (by dsimp [c0]; ring) h1 h2 (by rw [show (-c0 + -p : ℤ) = q by dsimp [c0]; ring]; exact hbdq.2)
      (by rcases hpq_ne with h | h <;> omega) rfl hx0.symm hy0.symm hxy ?_
    push_cast; linear_combination -hmod0
  · refine norm_two_nonneg (d0 := -c0) (d1 := -q) (d2 := -p) (s0 := 0) (s1 := y) (s2 := x)
      (by dsimp [c0]; ring) h1 h2 (by rw [show (-c0 + -q : ℤ) = p by dsimp [c0]; ring]; exact hbdp.2)
      (by rcases hpq_ne with h | h <;> omega) ?_ hy0.symm hx0.symm hxy.symm ?_
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · push_cast; linear_combination -hmod0
  · refine norm_two_nonneg (d0 := -p) (d1 := -q) (d2 := -c0) (s0 := x) (s1 := y) (s2 := 0)
      (by dsimp [c0]; ring) h1 h2 (by rw [show (-p + -q : ℤ) = c0 by dsimp [c0]; ring]; exact hbd0.2)
      (by rcases hpq_ne with h | h <;> omega) ?_
      hxy hx0 hy0 ?_
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · push_cast; linear_combination -hmod0

lemma threeGoodGaps_of_small_rel {m : ℕ} (hm5 : 5 ≤ m)
    (hm_ex : m ≠ 6 ∧ m ≠ 7 ∧ m ≠ 8 ∧ m ≠ 12)
    (x y : ZMod m) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (h2x : 2 * x ≠ 0) (h2y : 2 * y ≠ 0) (h2xy : 2 * (y - x) ≠ 0)
    (hgcd : Nat.gcd m (Nat.gcd x.val y.val) = 1)
    (p q : ℤ) (hpq_ne : p ≠ 0 ∨ q ≠ 0)
    (hp_bd : |p| ≤ 4) (hq_bd : |q| ≤ 4) (hpq_bd : |p + q| ≤ 4)
    (hdvd : (m : ℤ) ∣ p * (x.val : ℤ) + q * (y.val : ℤ)) :
    ∃ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * x, (t : ZMod m) * y} : Finset (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  have hm_rel : (p : ZMod m) * x + (q : ZMod m) * y = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd
    push_cast at this
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  rcases normalize_small_rel hx0 hy0 hxy p q hpq_ne hp_bd hq_bd hpq_bd hm_rel with
    ⟨a0, a1, u, v, w, ha1, ha01, ha0, hsum4, hset, huv, huw, hvw, hrel⟩
  have h_no_half : ∀ p1 p2 : ZMod m, p1 ∈ ({0, x, y} : Finset (ZMod m)) →
      p2 ∈ ({0, x, y} : Finset (ZMod m)) → p1 ≠ p2 → 2 * (p1 - p2) ≠ 0 := by
    intro p1 p2 hp1 hp2 hpne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl
    · exact absurd rfl hpne
    · simpa [mul_neg] using h2x
    · simpa [mul_neg] using h2y
    · simpa using h2x
    · exact absurd rfl hpne
    · intro h; apply h2xy; linear_combination -h
    · simpa using h2y
    · exact h2xy
    · exact absurd rfl hpne
  have hu_mem : u ∈ ({0, x, y} : Finset (ZMod m)) := by rw [← hset]; simp
  have hv_mem : v ∈ ({0, x, y} : Finset (ZMod m)) := by rw [← hset]; simp
  have hw_mem : w ∈ ({0, x, y} : Finset (ZMod m)) := by rw [← hset]; simp
  have h2uw : 2 * (u - w) ≠ 0 := h_no_half u w hu_mem hw_mem huw
  have hgcd_uw : Nat.gcd m (Nat.gcd (u - w).val (v - w).val) = 1 := gcd_perm_sub hset hgcd
  have hperm_shift : ∀ p1 p2 p3 : ZMod m,
      ({p1, p2, p3} : Finset (ZMod m)) = ({0, x, y} : Finset (ZMod m)) →
      ∀ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * (p1 - p3), (t : ZMod m) * (p2 - p3)} : Finset (ZMod m)) →
      HasThreeGoodGaps m ({0, (t : ZMod m) * x, (t : ZMod m) * y} : Finset (ZMod m)) := by
    intro p1 p2 p3 hp_set t ⟨a, b, hab, hbm, h2a, h2ba, h2mb, h0A, haA, hbA⟩
    have ha_pos : 0 < a := by omega
    have hab_lt : a < b := by omega
    have h0a_ne : (0 : ZMod m) ≠ (a : ZMod m) := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have h0b_ne : (0 : ZMod m) ≠ (b : ZMod m) := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hbm] at this
      omega
    have hab_ne : (a : ZMod m) ≠ (b : ZMod m) := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast, Nat.mod_eq_of_lt hbm] at this
      omega
    set A : Finset (ZMod m) := {0, (t : ZMod m) * (p1 - p3), (t : ZMod m) * (p2 - p3)}
    have hsubA : ({0, (a : ZMod m), (b : ZMod m)} : Finset (ZMod m)) ⊆ A := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard_3 : ({0, (a : ZMod m), (b : ZMod m)} : Finset (ZMod m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hab_ne]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h0a_ne, h0b_ne⟩
    have hA_card : A.card ≤ 3 := Finset.card_le_three
    have hA_eq : ({0, (a : ZMod m), (b : ZMod m)} : Finset (ZMod m)) = A :=
      Finset.eq_of_subset_of_card_le hsubA (by omega)
    have hmem_p : ∀ q : ZMod m, q ∈ ({p1, p2, p3} : Finset (ZMod m)) →
        (t : ZMod m) * q ∈ ({0, (t : ZMod m) * x, (t : ZMod m) * y} : Finset (ZMod m)) := by
      intro q hq
      rw [hp_set] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      rcases hq with rfl | rfl | rfl
      · left; simp
      · right; left; rfl
      · right; right; rfl
    have hsub_shift : ∀ z : ZMod m, z ∈ ({0, (a : ZMod m), (b : ZMod m)} : Finset (ZMod m)) →
        z + (t : ZMod m) * p3 ∈ ({0, (t : ZMod m) * x, (t : ZMod m) * y} : Finset (ZMod m)) := by
      intro z hz
      rw [hA_eq] at hz
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simpa using hmem_p p3 (by simp)
      · rw [show (t : ZMod m) * (p1 - p3) + (t : ZMod m) * p3 = (t : ZMod m) * p1 by ring]
        exact hmem_p p1 (by simp)
      · rw [show (t : ZMod m) * (p2 - p3) + (t : ZMod m) * p3 = (t : ZMod m) * p2 by ring]
        exact hmem_p p2 (by simp)
    have h0r : (t : ZMod m) * p3 = 0 ∨ (t : ZMod m) * p3 = -(a : ZMod m) ∨
        (t : ZMod m) * p3 = -(b : ZMod m) := by
      have h0p : (0 : ZMod m) ∈ ({p1, p2, p3} : Finset (ZMod m)) := by rw [hp_set]; simp
      have hneg_mem : -((t : ZMod m) * p3) ∈ A := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0p
        rcases h0p with h01 | h02 | h03
        · have : -((t : ZMod m) * p3) = (t : ZMod m) * (p1 - p3) := by rw [← h01]; ring
          rw [this]; simp [A]
        · have : -((t : ZMod m) * p3) = (t : ZMod m) * (p2 - p3) := by rw [← h02]; ring
          rw [this]; simp [A]
        · have : -((t : ZMod m) * p3) = 0 := by rw [← h03]; ring
          rw [this]; simp [A]
      rw [← hA_eq] at hneg_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hneg_mem
      rcases hneg_mem with h | h | h
      · left; exact neg_eq_zero.mp h
      · right; left; linear_combination -h
      · right; right; linear_combination -h
    exact hasThreeGoodGaps_insert_shift hsub_shift (by simp) h0r hab hbm h2a h2ba h2mb
  have ha0_hi : a0 ≤ 4 := by omega
  interval_cases a0
  · have ha1_cases : a1 = 0 ∨ a1 = 1 := by omega
    rcases ha1_cases with rfl | rfl
    · exfalso
      have : u - w = 0 := by simpa using hrel
      exact huw (sub_eq_zero.mp this)
    · have hsum : (u - w) + (v - w) = 0 := by simpa using hrel
      rcases case_1_1 hm5 (u - w) (v - w) hsum hgcd_uw with ⟨t, ht⟩
      exact ⟨t, hperm_shift u v w hset t ht⟩
  · have ha1_cases : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 := by omega
    rcases ha1_cases with rfl | rfl | rfl
    · exfalso
      have : 2 * (u - w) = 0 := by simpa using hrel
      exact h2uw this
    · have hrel_u : v - u = 3 * (w - u) := by linear_combination hrel
      have hset_u : ({w, v, u} : Finset (ZMod m)) = ({0, x, y} : Finset (ZMod m)) := by
        rw [← hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hgcd_u : Nat.gcd m (w - u).val = 1 := by
        have h1 : Nat.gcd m (Nat.gcd (w - u).val (v - u).val) = 1 := gcd_perm_sub hset_u hgcd
        set d := Nat.gcd m (w - u).val
        have hdm : d ∣ m := Nat.gcd_dvd_left _ _
        have hdwu : d ∣ (w - u).val := Nat.gcd_dvd_right _ _
        have hdvu : d ∣ (v - u).val := by
          have : (m : ℤ) ∣ 3 * ((w - u).val : ℤ) - ((v - u).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hrel_u, sub_self]
          rcases dvd_trans (Int.ofNat_dvd.mpr hdm) this with ⟨k, hk⟩
          rcases Int.ofNat_dvd.mpr hdwu with ⟨l, hl⟩
          exact Int.ofNat_dvd.mp ⟨3 * l - k, by linarith⟩
        exact Nat.dvd_one.mp (h1 ▸ Nat.dvd_gcd hdm (Nat.dvd_gcd hdwu hdvu))
      rcases case_2_1 hm5 hm_ex.1 hm_ex.2.1 hm_ex.2.2.1 hm_ex.2.2.2 (w - u) hgcd_u with ⟨t, ht⟩
      rw [← hrel_u] at ht
      exact ⟨t, hperm_shift w v u hset_u t ht⟩
    · have h2sum : 2 * ((u - w) + (v - w)) = 0 := by linear_combination hrel
      rcases case_2_2 hm5 hm_ex.1 hm_ex.2.2.1 hm_ex.2.2.2 (u - w) (v - w) h2sum hgcd_uw with ⟨t, ht⟩
      exact ⟨t, hperm_shift u v w hset t ht⟩
  · have ha1_cases : a1 = 0 ∨ a1 = 1 := by omega
    rcases ha1_cases with rfl | rfl
    · have h3u : 3 * (u - w) = 0 := by simpa using hrel
      rcases case_3_0 hm5 hm_ex.1 (u - w) (v - w) (sub_ne_zero.mpr huw) h3u hgcd_uw with ⟨t, ht⟩
      exact ⟨t, hperm_shift u v w hset t ht⟩
    · have hrel_u : v - u = 4 * (w - u) := by linear_combination hrel
      have hset_u : ({w, v, u} : Finset (ZMod m)) = ({0, x, y} : Finset (ZMod m)) := by
        rw [← hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hgcd_u : Nat.gcd m (w - u).val = 1 := by
        have h1 : Nat.gcd m (Nat.gcd (w - u).val (v - u).val) = 1 := gcd_perm_sub hset_u hgcd
        set d := Nat.gcd m (w - u).val
        have hdm : d ∣ m := Nat.gcd_dvd_left _ _
        have hdwu : d ∣ (w - u).val := Nat.gcd_dvd_right _ _
        have hdvu : d ∣ (v - u).val := by
          have : (m : ℤ) ∣ 4 * ((w - u).val : ℤ) - ((v - u).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hrel_u, sub_self]
          rcases dvd_trans (Int.ofNat_dvd.mpr hdm) this with ⟨k, hk⟩
          rcases Int.ofNat_dvd.mpr hdwu with ⟨l, hl⟩
          exact Int.ofNat_dvd.mp ⟨4 * l - k, by linarith⟩
        exact Nat.dvd_one.mp (h1 ▸ Nat.dvd_gcd hdm (Nat.dvd_gcd hdwu hdvu))
      rcases case_3_1 hm5 hm_ex.1 hm_ex.2.1 hm_ex.2.2.1 hm_ex.2.2.2 (w - u) hgcd_u with ⟨t, ht⟩
      rw [← hrel_u] at ht
      exact ⟨t, hperm_shift w v u hset_u t ht⟩
  · have ha1_zero : a1 = 0 := by omega
    subst ha1_zero
    have h4u : 4 * (u - w) = 0 := by simpa using hrel
    rcases case_4_0 hm5 hm_ex.2.2.1 hm_ex.2.2.2 (u - w) (v - w) h2uw h4u hgcd_uw with ⟨t, ht⟩
    exact ⟨t, hperm_shift u v w hset t ht⟩

lemma three_elem_good {m : ℕ} (hm3 : 3 ≤ m)
    (hm_ex : m ≠ 7 ∧ m ≠ 8 ∧ m ≠ 12)
    (x y : ZMod m) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (h2x : 2 * x ≠ 0) (h2y : 2 * y ≠ 0) (h2xy : 2 * (y - x) ≠ 0)
    (hgcd : Nat.gcd m (Nat.gcd x.val y.val) = 1) :
    ∃ t : ℕ, HasThreeGoodGaps m ({0, (t : ZMod m) * x, (t : ZMod m) * y} : Finset (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  by_cases hm3_eq : m = 3
  · subst hm3_eq
    have hx_lt : x.val < 3 := ZMod.val_lt x
    have hy_lt : y.val < 3 := ZMod.val_lt y
    have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 (ZMod.val_injective 3 (by simpa using h))
    have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h => hy0 (ZMod.val_injective 3 (by simpa using h))
    have hxy_val : x.val ≠ y.val := fun h => hxy (ZMod.val_injective 3 h)
    refine ⟨1, 1, 2, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩ <;>
    · interval_cases hx : x.val <;> interval_cases hy : y.val <;> try contradiction
      all_goals
        (have hx_eq : x = (x.val : ZMod 3) := (ZMod.natCast_zmod_val x).symm
         have hy_eq : y = (y.val : ZMod 3) := (ZMod.natCast_zmod_val y).symm
         rw [hx_eq, hy_eq, hx, hy]; simp)
  · by_cases hm4_eq : m = 4
    · subst hm4_eq
      exfalso
      have hx_lt : x.val < 4 := ZMod.val_lt x
      have hy_lt : y.val < 4 := ZMod.val_lt y
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 (ZMod.val_injective 4 (by simpa using h))
      have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h => hy0 (ZMod.val_injective 4 (by simpa using h))
      have hx2 : x.val ≠ 2 := fun h => h2x (by rw [← ZMod.natCast_zmod_val x, h]; decide)
      have hy2 : y.val ≠ 2 := fun h => h2y (by rw [← ZMod.natCast_zmod_val y, h]; decide)
      have hxy_val : x.val ≠ y.val := fun h => hxy (ZMod.val_injective 4 h)
      interval_cases hx : x.val <;> interval_cases hy : y.val <;> try omega
      · apply h2xy; rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hx, hy]; decide
      · apply h2xy; rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hx, hy]; decide
    · by_cases hm6_eq : m = 6
      · subst hm6_eq
        have h2z_cases : ∀ z : ZMod 6, 2 * z ≠ 0 → 2 * z = 2 ∨ 2 * z = 4 := by
          intro z hz
          have hz_lt : z.val < 6 := ZMod.val_lt z
          interval_cases hz' : z.val <;>
            (try (exfalso; apply hz; rw [← ZMod.natCast_zmod_val z, hz']; decide)) <;>
            (rw [← ZMod.natCast_zmod_val z, hz']; decide)
        have h2x_c := h2z_cases x h2x
        have h2y_c := h2z_cases y h2y
        have h2xy_ne : (2 : ZMod 6) * x ≠ (2 : ZMod 6) * y := fun h =>
          h2xy (by linear_combination -h)
        refine ⟨2, 2, 4, by omega, by omega, by omega, by omega, by omega, by simp, ?_, ?_⟩ <;>
        · rcases h2x_c with hx2 | hx4 <;> rcases h2y_c with hy2 | hy4
          · exact absurd (hx2.trans hy2.symm) h2xy_ne
          · simp [hx2, hy4]
          · simp [hx4, hy2]
          · exact absurd (hx4.trans hy4.symm) h2xy_ne
      · have hm5 : 5 ≤ m := by omega
        rcases exists_small_relation (by omega : 4 ≤ m) x y hgcd with
          ⟨k, hk2, hk_min, _, p, q, hpq_ne, hp_bd, hq_bd, hpq_bd, hdvd, hcop⟩
        by_cases hM_big : 5 ≤ max (max |p| |q|) |p + q|
        · have hk3 : 3 ≤ k := by
            by_contra hk2_lt
            have hk_eq2 : k = 2 := by omega
            subst hk_eq2
            omega
          have hm_lo : 3 * (k - 1) ^ 2 + 3 * (k - 1) + 1 ≤ m := by
            rcases hk_min with rfl | h
            · omega
            · exact h
          exact threeGoodGaps_of_large_rel hk3 hm_lo x y hgcd p q hp_bd hq_bd hpq_bd hM_big hdvd hcop
        · have hM_sm : max (max |p| |q|) |p + q| ≤ 4 := by omega
          exact threeGoodGaps_of_small_rel hm5 ⟨hm6_eq, hm_ex.1, hm_ex.2.1, hm_ex.2.2⟩ x y
            hx0 hy0 hxy h2x h2y h2xy hgcd p q hpq_ne
            (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM_sm)
            (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM_sm)
            (le_trans (le_max_right _ _) hM_sm) hdvd

/-! ### Part 4: Finite verification (n = 7, 8, 12), scaling, Case A, and main theorem -/

private def checkAll (n : ℕ) (cands : List ℕ) : Bool :=
  (List.range n).all fun c => (List.range c).all fun b => (List.range b).all fun a =>
    a == 0 || cands.any fun D =>
      (D ||| D >>> a ||| D >>> b ||| D >>> c) % 2 ^ n == 2 ^ n - 1 &&
      (D >>> n ||| D >>> (n - a) ||| D >>> (n - b) ||| D >>> (n - c)) % 2 ^ n == 2 ^ n - 1

private lemma stab_of_check {n : ℕ} [NeZero n] (cands : List ℕ) (hcheck : checkAll n cands = true)
    (hcands : ∀ D ∈ cands, 2 * (((range (2 * n)).filter (D.testBit ·)).image (Nat.cast : ℕ → ZMod n)).card < n)
    {S : Finset (ZMod n)} (hS4 : S.card = 4) (h0 : (0 : ZMod n) ∈ S) :
    ∃ X : Finset (ZMod n), 2 * X.card < n ∧
      ∀ z : ZMod n, (∃ s ∈ S, z + s ∈ X) ∧ (∃ s ∈ S, z - s ∈ X) := by
  have hT : ((S.erase 0).image ZMod.val).card = 3 := by
    rw [card_image_of_injective _ (ZMod.val_injective n), card_erase_of_mem h0, hS4]
  set f := ((S.erase 0).image ZMod.val).orderEmbOfFin hT
  have hm : ∀ i, (0 < f i ∧ f i < n) ∧ ((f i : ℕ) : ZMod n) ∈ S := fun i => by
    obtain ⟨u, hu, e⟩ := mem_image.1 (orderEmbOfFin_mem _ hT i)
    rw [← e]; rw [mem_erase] at hu; simp [ZMod.val_pos, hu, ZMod.val_lt]
  simp only [checkAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    Bool.and_eq_true] at hcheck
  obtain h | ⟨D, hD, h1, h2⟩ := hcheck _ (hm 2).1.2 _ (f.strictMono (by decide : (1 : Fin 3) < 2)) _
    (f.strictMono (by decide : (0 : Fin 3) < 1))
  · exact absurd h (hm 0).1.1.ne'
  refine ⟨_, hcands D hD, fun z => ?_⟩
  have key : ∀ x, x % 2 ^ n = 2 ^ n - 1 → x.testBit z.val := fun x hx => by
    simpa [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, ZMod.val_lt] using
      congrArg (Nat.testBit · z.val) hx
  have mem : ∀ i < 2 * n, D.testBit i → (i : ZMod n) ∈ ((range (2 * n)).filter (D.testBit ·)).image Nat.cast :=
    fun i hi hb => mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 hi, hb⟩)
  have hz := ZMod.val_lt z
  have h1 := key _ h1
  have h2 := key _ h2
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h1 h2
  constructor
  · rcases h1 with ((h | h) | h) | h
    · exact ⟨0, h0, by simpa using mem _ (by omega) h⟩
    all_goals exact ⟨_, (hm _).2, by simpa [add_comm] using mem _ (by have := (hm 0).1; have := (hm 1).1; have := (hm 2).1; omega) h⟩
  · rcases h2 with ((h | h) | h) | h
    · exact ⟨0, h0, by simpa using mem _ (by omega) h⟩
    all_goals exact ⟨_, (hm _).2, by simpa [Nat.cast_sub (hm _).1.2.le, add_comm, sub_eq_add_neg] using mem _ (by omega) h⟩

private lemma dvd_val_sub {n G : ℕ} [NeZero n] {x y : ZMod n} (hG : G ∣ n) (hx : G ∣ x.val)
    (hy : G ∣ y.val) : G ∣ (y - x).val := by
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ZMod.cast_sub hG, ← ZMod.natCast_val, ← ZMod.natCast_val,
    (ZMod.natCast_eq_zero_iff _ _).2 hx, (ZMod.natCast_eq_zero_iff _ _).2 hy, sub_zero]

private lemma three_subset_params {n : ℕ} (hn : 0 < n) (p0 p1 p2 : ZMod n)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h201 : 2 * (p1 - p0) ≠ 0) (h202 : 2 * (p2 - p0) ≠ 0) (h212 : 2 * (p2 - p1) ≠ 0) :
    let x := p1 - p0
    let y := p2 - p0
    let g := Nat.gcd n (Nat.gcd x.val y.val)
    let m := n / g
    let x' : ZMod m := ((x.val / g : ℕ) : ZMod m)
    let y' : ZMod m := ((y.val / g : ℕ) : ZMod m)
    0 < g ∧ g ∣ n ∧ n = g * m ∧ 3 ≤ m ∧
      x' ≠ 0 ∧ y' ≠ 0 ∧ x' ≠ y' ∧
      2 * x' ≠ 0 ∧ 2 * y' ≠ 0 ∧ 2 * (y' - x') ≠ 0 ∧
      Nat.gcd m (Nat.gcd x'.val y'.val) = 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  set x := p1 - p0
  set y := p2 - p0
  set g := Nat.gcd n (Nat.gcd x.val y.val)
  set m := n / g
  set x' : ZMod m := ((x.val / g : ℕ) : ZMod m)
  set y' : ZMod m := ((y.val / g : ℕ) : ZMod m)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h => by
    have := Nat.eq_zero_of_gcd_eq_zero_left h; omega
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left _ _
  have hg_dvd_x : g ∣ x.val := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hg_dvd_y : g ∣ y.val := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hn_eq : n = g * m := (Nat.mul_div_cancel' hg_dvd_n).symm
  have hx_eq : x.val = g * (x.val / g) := (Nat.mul_div_cancel' hg_dvd_x).symm
  have hy_eq : y.val = g * (y.val / g) := (Nat.mul_div_cancel' hg_dvd_y).symm
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hg_dvd_n) hg_pos
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hx_lt_m : x.val / g < m := Nat.div_lt_of_lt_mul (by rw [← hn_eq]; exact ZMod.val_lt x)
  have hy_lt_m : y.val / g < m := Nat.div_lt_of_lt_mul (by rw [← hn_eq]; exact ZMod.val_lt y)
  have hx'_val : x'.val = x.val / g := by
    dsimp [x']; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt_m]
  have hy'_val : y'.val = y.val / g := by
    dsimp [y']; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt_m]
  have hx0 : x ≠ 0 := sub_ne_zero.mpr h01.symm
  have hy0 : y ≠ 0 := sub_ne_zero.mpr h02.symm
  have hxy : x ≠ y := fun h => h12 (by linear_combination h)
  have hx'_ne0 : x' ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [hx'_val, ZMod.val_zero] at hval
    have : x.val = 0 := by rw [hx_eq, hval, mul_zero]
    exact hx0 (ZMod.val_injective n (by simpa using this))
  have hy'_ne0 : y' ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [hy'_val, ZMod.val_zero] at hval
    have : y.val = 0 := by rw [hy_eq, hval, mul_zero]
    exact hy0 (ZMod.val_injective n (by simpa using this))
  have hx'_ne_y' : x' ≠ y' := by
    intro h
    have hval := congrArg ZMod.val h
    rw [hx'_val, hy'_val] at hval
    exact hxy (ZMod.val_injective n (by rw [hx_eq, hy_eq, hval]))
  have hm3 : 3 ≤ m := by
    have hcard : ({0, x', y'} : Finset (ZMod m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hx'_ne_y']
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hx'_ne0.symm, hy'_ne0.symm⟩
    have hle := Finset.card_le_univ ({0, x', y'} : Finset (ZMod m))
    rwa [hcard, ZMod.card] at hle
  have h2x' : 2 * x' ≠ 0 := by
    intro h
    have hdvd : m ∣ 2 * (x.val / g) := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact h
    rcases hdvd with ⟨k, hk⟩
    have hn_dvd : n ∣ 2 * x.val := ⟨k, by
      calc 2 * x.val = 2 * (g * (x.val / g)) := by rw [← hx_eq]
        _ = g * (2 * (x.val / g)) := by ring
        _ = g * (m * k) := by rw [hk]
        _ = n * k := by rw [← mul_assoc, ← hn_eq]⟩
    apply h201
    have h0 := (ZMod.natCast_eq_zero_iff (2 * x.val) n).mpr hn_dvd
    push_cast at h0
    rwa [ZMod.natCast_zmod_val] at h0
  have h2y' : 2 * y' ≠ 0 := by
    intro h
    have hdvd : m ∣ 2 * (y.val / g) := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact h
    rcases hdvd with ⟨k, hk⟩
    have hn_dvd : n ∣ 2 * y.val := ⟨k, by
      calc 2 * y.val = 2 * (g * (y.val / g)) := by rw [← hy_eq]
        _ = g * (2 * (y.val / g)) := by ring
        _ = g * (m * k) := by rw [hk]
        _ = n * k := by rw [← mul_assoc, ← hn_eq]⟩
    apply h202
    have h0 := (ZMod.natCast_eq_zero_iff (2 * y.val) n).mpr hn_dvd
    push_cast at h0
    rwa [ZMod.natCast_zmod_val] at h0
  have h2xy' : 2 * (y' - x') ≠ 0 := by
    intro h
    have hdvd : (m : ℤ) ∣ 2 * (((y.val / g : ℕ) : ℤ) - ((x.val / g : ℕ) : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast]
      dsimp [x', y'] at h; exact h
    rcases hdvd with ⟨k, hk⟩
    have hn_dvd : (n : ℤ) ∣ 2 * ((y.val : ℤ) - (x.val : ℤ)) := ⟨k, by
      have hx_z : (x.val : ℤ) = (g : ℤ) * ((x.val / g : ℕ) : ℤ) := by exact_mod_cast hx_eq
      have hy_z : (y.val : ℤ) = (g : ℤ) * ((y.val / g : ℕ) : ℤ) := by exact_mod_cast hy_eq
      calc 2 * ((y.val : ℤ) - (x.val : ℤ))
          = (g : ℤ) * (2 * (((y.val / g : ℕ) : ℤ) - ((x.val / g : ℕ) : ℤ))) := by
              rw [hx_z, hy_z]; ring
        _ = (g : ℤ) * ((m : ℤ) * k) := by rw [hk]
        _ = (n : ℤ) * k := by rw [← mul_assoc, ← Nat.cast_mul, ← hn_eq]⟩
    apply h212
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hn_dvd
    push_cast at h0
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
    convert h0 using 1
    dsimp [x, y]; ring
  have hgcd' : Nat.gcd m (Nat.gcd x'.val y'.val) = 1 := by
    set d := Nat.gcd m (Nat.gcd x'.val y'.val)
    have hdm : d ∣ m := Nat.gcd_dvd_left _ _
    have hdx' : d ∣ x'.val := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hdy' : d ∣ y'.val := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hdg_n : d * g ∣ n := by rw [hn_eq, mul_comm]; exact Nat.mul_dvd_mul_left g hdm
    have hdg_x : d * g ∣ x.val := by
      rw [hx_eq, mul_comm]; exact Nat.mul_dvd_mul_left g (hx'_val ▸ hdx')
    have hdg_y : d * g ∣ y.val := by
      rw [hy_eq, mul_comm]; exact Nat.mul_dvd_mul_left g (hy'_val ▸ hdy')
    have hdg_g : d * g ∣ g := Nat.dvd_gcd hdg_n (Nat.dvd_gcd hdg_x hdg_y)
    have hd1 : d ∣ 1 := (Nat.mul_dvd_mul_iff_right hg_pos).mp (by simpa using hdg_g)
    exact Nat.dvd_one.mp hd1
  exact ⟨hg_pos, hg_dvd_n, hn_eq, hm3, hx'_ne0, hy'_ne0, hx'_ne_y', h2x', h2y', h2xy', hgcd'⟩

private lemma stab_of_three_subset_of_gaps {n : ℕ} (hn : 0 < n) {S : Finset (ZMod n)}
    (p0 p1 p2 : ZMod n) (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S)
    (t : ℕ)
    (hgaps : let x := p1 - p0; let y := p2 - p0; let g := Nat.gcd n (Nat.gcd x.val y.val)
             let m := n / g; let x' := ((x.val / g : ℕ) : ZMod m); let y' := ((y.val / g : ℕ) : ZMod m)
             HasThreeGoodGaps m ({0, (t : ZMod m) * x', (t : ZMod m) * y'} : Finset (ZMod m))) :
    ∃ X : Finset (ZMod n), 2 * X.card < n ∧
      ∀ a : ZMod n, (∃ s ∈ S, a + s ∈ X) ∧ (∃ s ∈ S, a - s ∈ X) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  set x := p1 - p0
  set y := p2 - p0
  set g := Nat.gcd n (Nat.gcd x.val y.val)
  set m := n / g
  set x' : ZMod m := ((x.val / g : ℕ) : ZMod m)
  set y' : ZMod m := ((y.val / g : ℕ) : ZMod m)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h => by
    have := Nat.eq_zero_of_gcd_eq_zero_left h; omega
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left _ _
  have hg_dvd_x : g ∣ x.val := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hg_dvd_y : g ∣ y.val := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hn_eq : n = g * m := (Nat.mul_div_cancel' hg_dvd_n).symm
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hg_dvd_n) hg_pos
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  rcases hgaps with ⟨a_m, b_m, hab_m, hbm_m', h2a_m', h2ba_m', h2mb_m', _, ha_m, hb_m⟩
  have hbm_m : b_m < m := hbm_m'
  have h2a_m : 2 * a_m < m := h2a_m'
  have h2ba_m : 2 * (b_m - a_m) < m := h2ba_m'
  have h2mb_m : 2 * (m - b_m) < m := h2mb_m'
  have ha_pos : 0 < a_m := by omega
  have hm3 : 3 ≤ m := by omega
  set t' := t % m
  have ht'_eq : (t' : ZMod m) = (t : ZMod m) := by dsimp [t']; simp
  have ht'_pos : 0 < t' := by
    by_contra ht0
    have ht'0 : t' = 0 := by omega
    have ht_zero : (t : ZMod m) = 0 := by rw [← ht'_eq, ht'0]; simp
    rw [ht_zero, zero_mul, zero_mul] at ha_m
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at ha_m
    have := congrArg ZMod.val ha_m
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
    omega
  set c := Nat.gcd t' n
  set d := n / c
  set u := t' / c
  have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h => by
    have := Nat.eq_zero_of_gcd_eq_zero_left h; omega
  have hc_dvd_n : c ∣ n := Nat.gcd_dvd_right _ _
  have hc_dvd_t' : c ∣ t' := Nat.gcd_dvd_left _ _
  have hn_cd : n = c * d := (Nat.mul_div_cancel' hc_dvd_n).symm
  have ht'_cu : t' = c * u := (Nat.mul_div_cancel' hc_dvd_t').symm
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hc_dvd_n) hc_pos
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have hcop_ud : Nat.Coprime u d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set e := Nat.gcd u d
    have het : e * c ∣ t' := by
      rw [ht'_cu, mul_comm e c]; exact Nat.mul_dvd_mul_left c (Nat.gcd_dvd_left u d)
    have hen : e * c ∣ n := by
      rw [hn_cd, mul_comm e c]; exact Nat.mul_dvd_mul_left c (Nat.gcd_dvd_right u d)
    have hec : e * c ∣ c := Nat.dvd_gcd het hen
    exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_right hc_pos).mp (by simpa using hec))
  apply stab_shift p0
  refine stab_of_coversHalf hn_cd hc_pos hd_pos hcop_ud ?_
  apply coversHalf_of_threeGoodGaps
  have hlifting : ∀ k : ℕ, k < m →
      (k : ZMod m) ∈ ({0, (t : ZMod m) * x', (t : ZMod m) * y'} : Finset (ZMod m)) →
      c ∣ g * k ∧ ((g * k / c : ℕ) : ZMod d) ∈
        ((S.image (· - p0)).image (fun s : ZMod n => ((u * s.val : ℕ) : ZMod d))) := by
    intro k hkm hk_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
    have hcase_s : ∀ s : ZMod n, s ∈ S.image (· - p0) → g ∣ s.val →
        (k : ZMod m) = (t : ZMod m) * ((s.val / g : ℕ) : ZMod m) →
        c ∣ g * k ∧ ((g * k / c : ℕ) : ZMod d) ∈
          ((S.image (· - p0)).image (fun z : ZMod n => ((u * z.val : ℕ) : ZMod d))) := by
      intro s hs_S hg_s hk_mod
      rw [← ht'_eq] at hk_mod
      have hk_rem : k = (t' * (s.val / g)) % m := by
        have heq_val := congrArg ZMod.val hk_mod
        have h1 : ((t' : ZMod m) * ((s.val / g : ℕ) : ZMod m)).val = (t' * (s.val / g)) % m := by
          rw [← Nat.cast_mul, ZMod.val_natCast]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkm, h1] at heq_val
        exact heq_val
      have hts_eq : t' * s.val = (t' * (s.val / g) / m) * n + g * k := by
        have hs_eq : g * (s.val / g) = s.val := Nat.mul_div_cancel' hg_s
        have hdm := Nat.div_add_mod (t' * (s.val / g)) m
        calc t' * s.val = t' * (g * (s.val / g)) := by rw [hs_eq]
          _ = g * (t' * (s.val / g)) := by ring
          _ = g * (m * (t' * (s.val / g) / m) + (t' * (s.val / g)) % m) := by rw [hdm]
          _ = (t' * (s.val / g) / m) * (g * m) + g * k := by rw [hk_rem]; ring
          _ = (t' * (s.val / g) / m) * n + g * k := by rw [← hn_eq]
      have hc_gk : c ∣ g * k := by
        have h1 : c ∣ t' * s.val := dvd_mul_of_dvd_left hc_dvd_t' s.val
        have h2 : c ∣ (t' * (s.val / g) / m) * n := dvd_mul_of_dvd_right hc_dvd_n _
        rw [hts_eq] at h1
        exact (Nat.dvd_add_right h2).mp h1
      refine ⟨hc_gk, Finset.mem_image.mpr ⟨s, hs_S, ?_⟩⟩
      have hu_eq_d : u * s.val = (t' * (s.val / g) / m) * d + g * k / c := by
        apply Nat.eq_of_mul_eq_mul_left hc_pos
        calc c * (u * s.val) = (c * u) * s.val := by ring
          _ = t' * s.val := by rw [← ht'_cu]
          _ = (t' * (s.val / g) / m) * (c * d) + c * (g * k / c) := by
              rw [hts_eq, ← hn_cd, Nat.mul_div_cancel' hc_gk]
          _ = c * ((t' * (s.val / g) / m) * d + g * k / c) := by ring
      rw [hu_eq_d]
      push_cast
      rw [ZMod.natCast_self]
      ring
    rcases hk_mem with hk0 | hk_x | hk_y
    · have hk_zero : k = 0 := by
        have hv := congrArg ZMod.val hk0
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hkm, ZMod.val_zero] at hv
      subst hk_zero
      refine ⟨dvd_zero c, Finset.mem_image.mpr ⟨0, ?_, by simp⟩⟩
      exact Finset.mem_image.mpr ⟨p0, hp0, sub_self p0⟩
    · exact hcase_s x (Finset.mem_image.mpr ⟨p1, hp1, rfl⟩) hg_dvd_x hk_x
    · exact hcase_s y (Finset.mem_image.mpr ⟨p2, hp2, rfl⟩) hg_dvd_y hk_y
  rcases hlifting a_m (by omega) ha_m with ⟨hca, ha_mem⟩
  rcases hlifting b_m hbm_m hb_m with ⟨hcb, hb_mem⟩
  have h0_mem : (0 : ZMod d) ∈
      ((S.image (· - p0)).image (fun s : ZMod n => ((u * s.val : ℕ) : ZMod d))) :=
    Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨p0, hp0, sub_self p0⟩, by simp⟩
  set a_d := g * a_m / c
  set b_d := g * b_m / c
  have hca_eq : c * a_d = g * a_m := Nat.mul_div_cancel' hca
  have hcb_eq : c * b_d = g * b_m := Nat.mul_div_cancel' hcb
  have hcd_gm : c * d = g * m := by rw [← hn_cd, ← hn_eq]
  have had_bd : a_d ≤ b_d := by
    apply Nat.le_of_mul_le_mul_left _ hc_pos
    rw [hca_eq, hcb_eq]
    exact Nat.mul_le_mul_left g hab_m
  have hbd_d : b_d < d := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    rw [hcb_eq, hcd_gm]
    exact Nat.mul_lt_mul_of_pos_left hbm_m hg_pos
  have h2ad_d : 2 * a_d < d := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    calc c * (2 * a_d) = 2 * (c * a_d) := by ring
      _ = g * (2 * a_m) := by rw [hca_eq]; ring
      _ < g * m := Nat.mul_lt_mul_of_pos_left h2a_m hg_pos
      _ = c * d := hcd_gm.symm
  have h2bad_d : 2 * (b_d - a_d) < d := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    have h1 : c * (b_d - a_d) = g * (b_m - a_m) := by
      have : c * b_d = c * a_d + c * (b_d - a_d) := by rw [← Nat.mul_add, Nat.add_sub_cancel' had_bd]
      have : g * b_m = g * a_m + g * (b_m - a_m) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hab_m]
      linarith
    calc c * (2 * (b_d - a_d)) = 2 * (c * (b_d - a_d)) := by ring
      _ = g * (2 * (b_m - a_m)) := by rw [h1]; ring
      _ < g * m := Nat.mul_lt_mul_of_pos_left h2ba_m hg_pos
      _ = c * d := hcd_gm.symm
  have h2db_d : 2 * (d - b_d) < d := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    have h1 : c * (d - b_d) = g * (m - b_m) := by
      have : c * d = c * b_d + c * (d - b_d) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt hbd_d)]
      have : g * m = g * b_m + g * (m - b_m) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt hbm_m)]
      linarith
    calc c * (2 * (d - b_d)) = 2 * (c * (d - b_d)) := by ring
      _ = g * (2 * (m - b_m)) := by rw [h1]; ring
      _ < g * m := Nat.mul_lt_mul_of_pos_left h2mb_m hg_pos
      _ = c * d := hcd_gm.symm
  exact ⟨a_d, b_d, had_bd, hbd_d, h2ad_d, h2bad_d, h2db_d, h0_mem, ha_mem, hb_mem⟩

private lemma stab_of_three_subset {n : ℕ} (hn : 0 < n) {S : Finset (ZMod n)}
    (p0 p1 p2 : ZMod n) (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h201 : 2 * (p1 - p0) ≠ 0) (h202 : 2 * (p2 - p0) ≠ 0) (h212 : 2 * (p2 - p1) ≠ 0)
    (hm_ex : let x := p1 - p0; let y := p2 - p0; let g := Nat.gcd n (Nat.gcd x.val y.val)
            n / g ≠ 7 ∧ n / g ≠ 8 ∧ n / g ≠ 12) :
    ∃ X : Finset (ZMod n), 2 * X.card < n ∧
      ∀ a : ZMod n, (∃ s ∈ S, a + s ∈ X) ∧ (∃ s ∈ S, a - s ∈ X) := by
  have hp := three_subset_params hn p0 p1 p2 h01 h02 h12 h201 h202 h212
  rcases hp with ⟨_, _, _, hm3, hx', hy', hxy', h2x', h2y', h2xy', hgcd'⟩
  rcases three_elem_good hm3 hm_ex _ _ hx' hy' hxy' h2x' h2y' h2xy' hgcd' with ⟨t, ht⟩
  exact stab_of_three_subset_of_gaps hn p0 p1 p2 hp0 hp1 hp2 t ht

private lemma case_A_stab {n : ℕ} (hn : 0 < n) {S : Finset (ZMod n)} (hS4 : S.card = 4)
    (h0S : (0 : ZMod n) ∈ S)
    (hgcd : Nat.gcd n (S.gcd ZMod.val) = 1)
    (p0 p1 p2 p3 : ZMod n)
    (hset : ({p0, p1, p2, p3} : Finset (ZMod n)) = S)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h2_01 : 2 * (p1 - p0) = 0) (h2_23 : 2 * (p3 - p2) = 0) :
    ∃ X : Finset (ZMod n), 2 * X.card < n ∧
      ∀ a : ZMod n, (∃ s ∈ S, a + s ∈ X) ∧ (∃ s ∈ S, a - s ∈ X) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  apply stab_shift p0
  set S' := S.image (· - p0)
  set hel := p1 - p0
  set a := p2 - p0
  set b := p3 - p0
  have hhel_ne0 : hel ≠ 0 := sub_ne_zero.mpr h01.symm
  have h2hel : 2 * hel = 0 := h2_01
  have hhel_lt : hel.val < n := ZMod.val_lt hel
  have hhel_pos : 0 < hel.val := Nat.pos_of_ne_zero fun h =>
    hhel_ne0 (ZMod.val_injective n (by simpa using h))
  have hdvd2 : n ∣ 2 * hel.val := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val, h2hel]
  have h2_dvd_n : 2 ∣ n := by
    rcases hdvd2 with ⟨q, hq⟩
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq
    exact ⟨hel.val, hq.symm⟩
  rcases h2_dvd_n with ⟨h, rfl⟩
  have hhel_eq : hel.val = h := by
    rcases hdvd2 with ⟨q, hq⟩
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq
    omega
  have hhel_cast : hel = (h : ZMod (2 * h)) := by
    rw [← ZMod.natCast_zmod_val hel, hhel_eq]
  have hn4 : 4 ≤ 2 * h := by
    have hcard : S.card ≤ Fintype.card (ZMod (2 * h)) := Finset.card_le_univ S
    rwa [hS4, ZMod.card] at hcard
  have hh2 : 2 ≤ h := by omega
  have hb_eq : b = a + (h : ZMod (2 * h)) := by
    have hba_ne0 : b - a ≠ 0 := by
      dsimp [a, b]; intro h0; apply h23; linear_combination -h0
    have h2ba : 2 * (b - a) = 0 := by
      dsimp [a, b]; linear_combination h2_23
    have hba_pos : 0 < (b - a).val := Nat.pos_of_ne_zero fun h0 =>
      hba_ne0 (ZMod.val_injective (2 * h) (by simpa using h0))
    have hba_lt : (b - a).val < 2 * h := ZMod.val_lt (b - a)
    have hdvd_ba : 2 * h ∣ 2 * (b - a).val := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val, h2ba]
    have hba_val : (b - a).val = h := by
      rcases hdvd_ba with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      omega
    have hba_cast : b - a = (h : ZMod (2 * h)) := by
      rw [← ZMod.natCast_zmod_val (b - a), hba_val]
    linear_combination hba_cast
  have hcop_ha : Nat.gcd h a.val = 1 := by
    set d := Nat.gcd h a.val
    have hdh : d ∣ h := Nat.gcd_dvd_left _ _
    have hda : d ∣ a.val := Nat.gcd_dvd_right _ _
    have hd_2h : d ∣ 2 * h := dvd_mul_of_dvd_right hdh 2
    have hd_diffs : ∀ s ∈ S, (d : ℤ) ∣ (s.val : ℤ) - (p0.val : ℤ) := by
      intro s hs
      rw [← hset] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have h_from_diff : ∀ q : ZMod (2 * h), (d : ℤ) ∣ ((q - p0).val : ℤ) →
          (d : ℤ) ∣ (q.val : ℤ) - (p0.val : ℤ) := by
        intro q hq
        have hm : ((2 * h : ℕ) : ℤ) ∣ ((q - p0).val : ℤ) - ((q.val : ℤ) - (p0.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        rcases dvd_trans (Int.ofNat_dvd.mpr hd_2h) hm with ⟨k, hk⟩
        rcases hq with ⟨l, hl⟩
        exact ⟨l - k, by linarith⟩
      rcases hs with rfl | h1 | h2 | h3
      · simp
      · rw [h1]; exact h_from_diff p1 (Int.ofNat_dvd.mpr (by rw [show (p1 - p0).val = h from hhel_eq]; exact hdh))
      · rw [h2]; exact h_from_diff p2 (Int.ofNat_dvd.mpr hda)
      · rw [h3]; refine h_from_diff p3 ?_
        have hm : ((2 * h : ℕ) : ℤ) ∣ ((b).val : ℤ) - ((a.val : ℤ) + (h : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hb_eq, sub_self]
        rcases dvd_trans (Int.ofNat_dvd.mpr hd_2h) hm with ⟨k, hk⟩
        rcases Int.ofNat_dvd.mpr hda with ⟨l1, hl1⟩
        rcases Int.ofNat_dvd.mpr hdh with ⟨l2, hl2⟩
        exact ⟨k + l1 + l2, by linarith⟩
    have hd_p0 : d ∣ p0.val := by
      have h1 := hd_diffs 0 h0S
      rw [ZMod.val_zero, Int.natCast_zero, zero_sub, dvd_neg] at h1
      exact Int.ofNat_dvd.mp h1
    have hd_S : d ∣ S.gcd ZMod.val := by
      refine Finset.dvd_gcd fun s hs => ?_
      have h1 := hd_diffs s hs
      rcases h1 with ⟨l, hl⟩
      rcases Int.ofNat_dvd.mpr hd_p0 with ⟨k, hk⟩
      exact Int.ofNat_dvd.mp ⟨l + k, by linarith⟩
    exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hd_2h hd_S)
  rcases solve_mod_mul (by omega : 0 < h) hcop_ha (b := 1) with ⟨t0, ht0⟩
  set t : ℕ := if t0 % 2 = 1 then t0 else t0 + h
  have ht_mod_h : (t : ZMod h) * (a.val : ZMod h) = 1 := by
    have : NeZero h := ⟨by omega⟩
    dsimp [t]
    split_ifs
    · simpa using ht0
    · rw [Nat.cast_add, ZMod.natCast_self, add_zero]; simpa using ht0
  have ht_odd : t % 2 = 1 := by
    dsimp [t]
    split_ifs with hodd
    · exact hodd
    · by_cases hh_odd : h % 2 = 1
      · omega
      · exfalso
        have h2h : 2 ∣ h := Nat.dvd_of_mod_eq_zero (by omega)
        have hdiv : (h : ℤ) ∣ (t0 : ℤ) * (a.val : ℤ) - 1 := by
          have : NeZero h := ⟨by omega⟩
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ h).mp ?_
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
          rw [ht0, Nat.cast_one, sub_self]
        have h2dvd : (2 : ℤ) ∣ (t0 : ℤ) * (a.val : ℤ) - 1 := dvd_trans (Int.ofNat_dvd.mpr h2h) hdiv
        have ht0_even : 2 ∣ t0 := Nat.dvd_of_mod_eq_zero (Nat.mod_two_ne_one.mp hodd)
        have h2prod : (2 : ℤ) ∣ (t0 : ℤ) * (a.val : ℤ) :=
          dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr ht0_even) _
        rcases h2dvd with ⟨k1, hk1⟩
        rcases h2prod with ⟨k2, hk2⟩
        omega
  have ht_cop : Nat.Coprime t (2 * h) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd t (2 * h)
    have hdt : d ∣ t := Nat.gcd_dvd_left _ _
    have hd2h : d ∣ 2 * h := Nat.gcd_dvd_right _ _
    have hd_odd : d % 2 = 1 := by
      rcases hdt with ⟨k, hk⟩
      rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
      · exfalso
        have h2t : 2 ∣ t := by rw [hk]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd0) k
        omega
      · exact hd1
    have hd_h : d ∣ h := by
      rcases hd2h with ⟨k, hk⟩
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · rcases Nat.dvd_of_mod_eq_zero hk0 with ⟨m, rfl⟩
        exact ⟨m, by linarith⟩
      · exfalso
        have : d = 2 * (d / 2) + 1 := by omega
        have : k = 2 * (k / 2) + 1 := by omega
        have hprod : d * k = 2 * (2 * (d / 2) * (k / 2) + d / 2 + k / 2) + 1 := by nlinarith
        omega
    have h_dvd_rel : (h : ℤ) ∣ (t : ℤ) * (a.val : ℤ) - 1 := by
      have : NeZero h := ⟨by omega⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ht_mod_h, sub_self]
    have hd_rel : (d : ℤ) ∣ (t : ℤ) * (a.val : ℤ) - 1 := dvd_trans (Int.ofNat_dvd.mpr hd_h) h_dvd_rel
    have hd_ta : (d : ℤ) ∣ (t : ℤ) * (a.val : ℤ) :=
      dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hdt) _
    have hd_1 : (d : ℤ) ∣ 1 := by
      rcases hd_rel with ⟨k, hk⟩
      rcases hd_ta with ⟨l, hl⟩
      exact ⟨l - k, by linarith⟩
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd_1)
  refine stab_of_coversHalf (c := 1) (d := 2 * h) (u := t) (by ring) (by omega) (by omega) ht_cop ?_
  apply coversHalf_of_fourGoodGaps
  have hmem_img : ∀ q ∈ S, ((t * (q - p0).val : ℕ) : ZMod (2 * h)) ∈
      (S'.image (fun s : ZMod (2 * h) => ((t * s.val : ℕ) : ZMod (2 * h)))) := fun q hq =>
    Finset.mem_image.mpr ⟨q - p0, Finset.mem_image.mpr ⟨q, hq, rfl⟩, rfl⟩
  have hcast_t : ∀ q : ZMod (2 * h), ((t * q.val : ℕ) : ZMod (2 * h)) = (t : ZMod (2 * h)) * q := by
    intro q; push_cast; rw [ZMod.natCast_zmod_val]
  have hp0_mem : p0 ∈ S := by rw [← hset]; simp
  have hp1_mem : p1 ∈ S := by rw [← hset]; simp
  have hp2_mem : p2 ∈ S := by rw [← hset]; simp
  have hp3_mem : p3 ∈ S := by rw [← hset]; simp
  have h0_mem : (0 : ZMod (2 * h)) ∈ S'.image (fun s : ZMod (2 * h) => ((t * s.val : ℕ) : ZMod (2 * h))) := by
    simpa [sub_self] using hmem_img p0 hp0_mem
  have h_h_mem : (h : ZMod (2 * h)) ∈ S'.image (fun s : ZMod (2 * h) => ((t * s.val : ℕ) : ZMod (2 * h))) := by
    have ht_mul_h : (t : ZMod (2 * h)) * (h : ZMod (2 * h)) = (h : ZMod (2 * h)) := by
      have hdm : t = 2 * (t / 2) + 1 := by omega
      have h2h0 : ((2 * (t / 2) : ℕ) : ZMod (2 * h)) * (h : ZMod (2 * h)) = 0 := by
        rw [← Nat.cast_mul, show 2 * (t / 2) * h = (t / 2) * (2 * h) by ring, Nat.cast_mul,
          ZMod.natCast_self, mul_zero]
      calc (t : ZMod (2 * h)) * (h : ZMod (2 * h))
          = ((2 * (t / 2) + 1 : ℕ) : ZMod (2 * h)) * (h : ZMod (2 * h)) := by rw [← hdm]
        _ = ((2 * (t / 2) : ℕ) : ZMod (2 * h)) * (h : ZMod (2 * h)) + (h : ZMod (2 * h)) := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        _ = (h : ZMod (2 * h)) := by rw [h2h0, zero_add]
    have h_eq : ((t * (p1 - p0).val : ℕ) : ZMod (2 * h)) = (h : ZMod (2 * h)) := by
      rw [hcast_t, show p1 - p0 = hel from rfl, hhel_cast, ht_mul_h]
    rw [← h_eq]; exact hmem_img p1 hp1_mem
  have h_1_or_h1 : (t : ZMod (2 * h)) * a = 1 ∨ (t : ZMod (2 * h)) * a = (h : ZMod (2 * h)) + 1 := by
    have : (h : ℤ) ∣ (t : ℤ) * (a.val : ℤ) - 1 := by
      have : NeZero h := ⟨by omega⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ht_mod_h, sub_self]
    rcases this with ⟨k, hk⟩
    have hq : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
    rcases hq with hke | hko
    · left
      have hd : ((2 * h : ℕ) : ℤ) ∣ (t : ℤ) * (a.val : ℤ) - 1 :=
        ⟨k / 2, by rw [hke] at hk; push_cast; linarith⟩
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * h)).mpr hd
      push_cast at h0; rw [ZMod.natCast_zmod_val] at h0
      exact sub_eq_zero.mp h0
    · right
      have hd : ((2 * h : ℕ) : ℤ) ∣ (t : ℤ) * (a.val : ℤ) - ((h : ℤ) + 1) :=
        ⟨k / 2, by rw [hko] at hk; push_cast; linarith⟩
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * h)).mpr hd
      push_cast at h0; rw [ZMod.natCast_zmod_val] at h0
      exact sub_eq_zero.mp h0
  have h1_mem : (1 : ZMod (2 * h)) ∈ S'.image (fun s : ZMod (2 * h) => ((t * s.val : ℕ) : ZMod (2 * h))) ∧
      ((h + 1 : ℕ) : ZMod (2 * h)) ∈ S'.image (fun s : ZMod (2 * h) => ((t * s.val : ℕ) : ZMod (2 * h))) := by
    have ha_mem := hmem_img p2 hp2_mem
    have hb_mem := hmem_img p3 hp3_mem
    rw [hcast_t] at ha_mem hb_mem
    have htb : (t : ZMod (2 * h)) * (p3 - p0) = (t : ZMod (2 * h)) * a + (h : ZMod (2 * h)) := by
      have ht_mul_h : (t : ZMod (2 * h)) * (h : ZMod (2 * h)) = (h : ZMod (2 * h)) := by
        have hdm : t = 2 * (t / 2) + 1 := by omega
        have h2h0 : ((2 * (t / 2) : ℕ) : ZMod (2 * h)) * (h : ZMod (2 * h)) = 0 := by
          rw [← Nat.cast_mul, show 2 * (t / 2) * h = (t / 2) * (2 * h) by ring, Nat.cast_mul,
            ZMod.natCast_self, mul_zero]
        calc (t : ZMod (2 * h)) * (h : ZMod (2 * h))
            = ((2 * (t / 2) + 1 : ℕ) : ZMod (2 * h)) * (h : ZMod (2 * h)) := by rw [← hdm]
          _ = ((2 * (t / 2) : ℕ) : ZMod (2 * h)) * (h : ZMod (2 * h)) + (h : ZMod (2 * h)) := by
                rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          _ = (h : ZMod (2 * h)) := by rw [h2h0, zero_add]
      rw [show p3 - p0 = b from rfl, hb_eq, mul_add, ht_mul_h]
    rw [htb] at hb_mem
    rcases h_1_or_h1 with hta1 | htah
    · rw [hta1] at ha_mem hb_mem
      refine ⟨by simpa using ha_mem, ?_⟩
      simpa [Nat.cast_add, add_comm] using hb_mem
    · rw [htah] at ha_mem hb_mem
      refine ⟨?_, by simpa [Nat.cast_add] using ha_mem⟩
      have h2h_eq : (h : ZMod (2 * h)) + 1 + (h : ZMod (2 * h)) = 1 := by
        calc (h : ZMod (2 * h)) + 1 + (h : ZMod (2 * h))
            = (2 : ZMod (2 * h)) * (h : ZMod (2 * h)) + 1 := by ring
          _ = ((2 * h : ℕ) : ZMod (2 * h)) + 1 := by norm_cast
          _ = 1 := by rw [ZMod.natCast_self, zero_add]
      rwa [h2h_eq] at hb_mem
  exact ⟨1, h, h + 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    h0_mem, by simpa using h1_mem.1, h_h_mem, h1_mem.2⟩

private lemma two_mul_eq_zero_unique {n : ℕ} (hn : 0 < n) {u v : ZMod n}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h2u : 2 * u = 0) (h2v : 2 * v = 0) : u = v := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h => hu0 (ZMod.val_injective n (by simpa using h))
  have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h => hv0 (ZMod.val_injective n (by simpa using h))
  have hu_lt := ZMod.val_lt u
  have hv_lt := ZMod.val_lt v
  have hdu : n ∣ 2 * u.val := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val, h2u]
  have hdv : n ∣ 2 * v.val := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val, h2v]
  rcases hdu with ⟨qu, hqu⟩
  rcases hdv with ⟨qv, hqv⟩
  have hqu1 : qu = 1 := by nlinarith
  have hqv1 : qv = 1 := by nlinarith
  exact ZMod.val_injective n (by nlinarith)

private lemma gcd_pair_of_subsets {n : ℕ} (hn : 0 < n) {S : Finset (ZMod n)} (h0S : (0 : ZMod n) ∈ S)
    (hgcd : Nat.gcd n (S.gcd ZMod.val) = 1)
    (p0 p1 p2 p3 : ZMod n) (hset : ({p0, p1, p2, p3} : Finset (ZMod n)) = S) :
    Nat.gcd (Nat.gcd n (Nat.gcd (p2 - p1).val (p3 - p1).val))
            (Nat.gcd n (Nat.gcd (p2 - p0).val (p3 - p0).val)) = 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  set ga := Nat.gcd n (Nat.gcd (p2 - p1).val (p3 - p1).val)
  set gb := Nat.gcd n (Nat.gcd (p2 - p0).val (p3 - p0).val)
  set d := Nat.gcd ga gb
  have hd_n : d ∣ n := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hd_21 : (d : ℤ) ∣ ((p2 - p1).val : ℤ) :=
    Int.ofNat_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have hd_20 : (d : ℤ) ∣ ((p2 - p0).val : ℤ) :=
    Int.ofNat_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have hd_30 : (d : ℤ) ∣ ((p3 - p0).val : ℤ) :=
    Int.ofNat_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  have h_sub : ∀ x y : ZMod n, (d : ℤ) ∣ ((x - y).val : ℤ) → (d : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
    intro x y hxy
    have hm : (n : ℤ) ∣ ((x - y).val : ℤ) - ((x.val : ℤ) - (y.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rcases dvd_trans (Int.ofNat_dvd.mpr hd_n) hm with ⟨k, hk⟩
    rcases hxy with ⟨l, hl⟩
    exact ⟨l - k, by linarith⟩
  have hd_p20 := h_sub p2 p0 hd_20
  have hd_p21 := h_sub p2 p1 hd_21
  have hd_p30 := h_sub p3 p0 hd_30
  have hd_diffs : ∀ s ∈ S, (d : ℤ) ∣ (s.val : ℤ) - (p0.val : ℤ) := by
    intro s hs
    rw [← hset] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp
    · rcases hd_p20 with ⟨a, ha⟩; rcases hd_p21 with ⟨b, hb⟩; exact ⟨a - b, by linarith⟩
    · exact hd_p20
    · exact hd_p30
  have hd_p0 : d ∣ p0.val := by
    have h1 := hd_diffs 0 h0S
    rw [ZMod.val_zero, Int.natCast_zero, zero_sub, dvd_neg] at h1
    exact Int.ofNat_dvd.mp h1
  have hd_S : d ∣ S.gcd ZMod.val := by
    refine Finset.dvd_gcd fun s hs => ?_
    rcases hd_diffs s hs with ⟨l, hl⟩
    rcases Int.ofNat_dvd.mpr hd_p0 with ⟨k, hk⟩
    exact Int.ofNat_dvd.mp ⟨l + k, by linarith⟩
  exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hd_n hd_S)

private lemma stab_n24 {S : Finset (ZMod 24)} (hS4 : S.card = 4) (h0 : (0 : ZMod 24) ∈ S) :
    ∃ X : Finset (ZMod 24), 2 * X.card < 24 ∧ ∀ a : ZMod 24, (∃ s ∈ S, a + s ∈ X) ∧ (∃ s ∈ S, a - s ∈ X) :=
  stab_of_check [93641650809509, 42426947769931, 34342963199, 154783936464497, 257018391282113,
    82753706738585] (by decide +kernel) (by decide +kernel) hS4 h0

lemma four_elem_reduced (n : ℕ) (hn : 0 < n) (S : Finset (ZMod n))
    (hS4 : S.card = 4) (h0 : (0 : ZMod n) ∈ S) (hgcd : Nat.gcd n (S.gcd ZMod.val) = 1) :
    ∃ X : Finset (ZMod n), 2 * X.card < n ∧
      ∀ a : ZMod n, (∃ s ∈ S, a + s ∈ X) ∧ (∃ s ∈ S, a - s ∈ X) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  by_cases hcaseA : ∃ p0 p1 p2 p3 : ZMod n,
      ({p0, p1, p2, p3} : Finset (ZMod n)) = S ∧
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      2 * (p1 - p0) = 0 ∧ 2 * (p3 - p2) = 0
  · rcases hcaseA with ⟨p0, p1, p2, p3, hset, h01, h02, h03, h12, h13, h23, h201, h223⟩
    exact case_A_stab hn hS4 h0 hgcd p0 p1 p2 p3 hset h01 h02 h03 h12 h13 h23 h201 h223
  · have hS4' := hS4
    rw [Finset.card_eq_four] at hS4'
    rcases hS4' with ⟨q0, q1, q2, q3, h01, h02, h03, h12, h13, h23, hset_q⟩
    have h_two_triples : ∃ a0 a1 u v : ZMod n,
        ({a0, a1, u, v} : Finset (ZMod n)) = S ∧
        a0 ≠ a1 ∧ a0 ≠ u ∧ a0 ≠ v ∧ a1 ≠ u ∧ a1 ≠ v ∧ u ≠ v ∧
        2 * (u - a1) ≠ 0 ∧ 2 * (v - a1) ≠ 0 ∧ 2 * (v - u) ≠ 0 ∧
        2 * (u - a0) ≠ 0 ∧ 2 * (v - a0) ≠ 0 ∧
        (∀ x y : ZMod n, x ∈ S → y ∈ S → x ≠ y → 2 * (x - y) ≠ 0 ∨ (x = a0 ∧ y = a1) ∨ (x = a1 ∧ y = a0)) := by
      by_cases hpair : ∃ p q : ZMod n, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ 2 * (p - q) = 0
      · rcases hpair with ⟨a0, a1, ha0S, ha1S, ha01, h2a⟩
        have h_er : ((S.erase a0).erase a1).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha01.symm, ha1S⟩),
              Finset.card_erase_of_mem ha0S, hS4]
        rw [Finset.card_eq_two] at h_er
        rcases h_er with ⟨u, v, huv, huv_set⟩
        have hu_mem : u ∈ (S.erase a0).erase a1 := huv_set ▸ (by simp : u ∈ ({u, v} : Finset (ZMod n)))
        have hv_mem : v ∈ (S.erase a0).erase a1 := huv_set ▸ (by simp : v ∈ ({u, v} : Finset (ZMod n)))
        have huS : u ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu_mem)
        have hvS : v ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv_mem)
        have ha1u : a1 ≠ u := (Finset.mem_erase.mp hu_mem).1.symm
        have ha1v : a1 ≠ v := (Finset.mem_erase.mp hv_mem).1.symm
        have ha0u : a0 ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu_mem)).1.symm
        have ha0v : a0 ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv_mem)).1.symm
        have hS_a : ({a0, a1, u, v} : Finset (ZMod n)) = S := by
          ext z; constructor
          · intro hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          · intro hz
            by_cases hza0 : z = a0
            · subst hza0; simp
            · by_cases hza1 : z = a1
              · subst hza1; simp
              · have hz_er : z ∈ ({u, v} : Finset (ZMod n)) := by
                  rw [← huv_set]
                  exact Finset.mem_erase.mpr ⟨hza1, Finset.mem_erase.mpr ⟨hza0, hz⟩⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz_er ⊢
                tauto
        have h2uv : 2 * (v - u) ≠ 0 := by
          intro h2
          apply hcaseA
          exact ⟨a0, a1, u, v, hS_a, ha01, ha0u, ha0v, ha1u, ha1v, huv, by simpa [mul_sub, sub_eq_add_neg] using (by linear_combination -h2a : 2 * (a1 - a0) = 0), h2⟩
        have h_unique_pair : ∀ x y : ZMod n, x ∈ S → y ∈ S → x ≠ y →
            2 * (x - y) ≠ 0 ∨ (x = a0 ∧ y = a1) ∨ (x = a1 ∧ y = a0) := by
          intro x y hxS hyS hxy
          rw [← hS_a] at hxS hyS
          have hu_a0 : 2 * (u - a0) ≠ 0 := fun h => by
            have : a0 - u = a0 - a1 := two_mul_eq_zero_unique hn (sub_ne_zero.mpr ha0u)
              (sub_ne_zero.mpr ha01) (by linear_combination -h) h2a
            exact ha1u (by linear_combination this)
          have hv_a0 : 2 * (v - a0) ≠ 0 := fun h => by
            have : a0 - v = a0 - a1 := two_mul_eq_zero_unique hn (sub_ne_zero.mpr ha0v)
              (sub_ne_zero.mpr ha01) (by linear_combination -h) h2a
            exact ha1v (by linear_combination this)
          have hu_a1 : 2 * (u - a1) ≠ 0 := fun h => by
            have : u - a1 = a0 - a1 := two_mul_eq_zero_unique hn (sub_ne_zero.mpr ha1u.symm)
              (sub_ne_zero.mpr ha01) h h2a
            exact ha0u (by linear_combination -this)
          have hv_a1 : 2 * (v - a1) ≠ 0 := fun h => by
            have : v - a1 = a0 - a1 := two_mul_eq_zero_unique hn (sub_ne_zero.mpr ha1v.symm)
              (sub_ne_zero.mpr ha01) h h2a
            exact ha0v (by linear_combination -this)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hyS
          rcases hxS with rfl | rfl | rfl | rfl <;> rcases hyS with rfl | rfl | rfl | rfl
          · exact absurd rfl hxy
          · right; left; exact ⟨rfl, rfl⟩
          · left; intro h; apply hu_a0; linear_combination -h
          · left; intro h; apply hv_a0; linear_combination -h
          · right; right; exact ⟨rfl, rfl⟩
          · exact absurd rfl hxy
          · left; intro h; apply hu_a1; linear_combination -h
          · left; intro h; apply hv_a1; linear_combination -h
          · left; exact hu_a0
          · left; exact hu_a1
          · exact absurd rfl hxy
          · left; intro h; apply h2uv; linear_combination -h
          · left; exact hv_a0
          · left; exact hv_a1
          · left; exact h2uv
          · exact absurd rfl hxy
        exact ⟨a0, a1, u, v, hS_a, ha01, ha0u, ha0v, ha1u, ha1v, huv,
          (h_unique_pair u a1 huS ha1S ha1u.symm).resolve_right (by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact ha0u h1.symm; exact ha1u h1.symm]),
          (h_unique_pair v a1 hvS ha1S ha1v.symm).resolve_right (by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact ha0v h1.symm; exact ha1v h1.symm]),
          h2uv,
          (h_unique_pair u a0 huS ha0S ha0u.symm).resolve_right (by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact ha0u h1.symm; exact ha1u h1.symm]),
          (h_unique_pair v a0 hvS ha0S ha0v.symm).resolve_right (by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact ha0v h1.symm; exact ha1v h1.symm]),
          h_unique_pair⟩
      · push Not at hpair
        exact ⟨q0, q1, q2, q3, hset_q.symm, h01, h02, h03, h12, h13, h23,
          hpair q2 q1 (by rw [hset_q]; simp) (by rw [hset_q]; simp) h12.symm,
          hpair q3 q1 (by rw [hset_q]; simp) (by rw [hset_q]; simp) h13.symm,
          hpair q3 q2 (by rw [hset_q]; simp) (by rw [hset_q]; simp) h23.symm,
          hpair q2 q0 (by rw [hset_q]; simp) (by rw [hset_q]; simp) h02.symm,
          hpair q3 q0 (by rw [hset_q]; simp) (by rw [hset_q]; simp) h03.symm,
          fun x y hx hy hxy => Or.inl (hpair x y hx hy hxy)⟩
    rcases h_two_triples with ⟨a0, a1, u, v, hS_a, ha01, ha0u, ha0v, ha1u, ha1v, huv,
      h2ua1, h2va1, h2vu, h2ua0, h2va0, hall_pairs⟩
    have ha0S : a0 ∈ S := by rw [← hS_a]; simp
    have ha1S : a1 ∈ S := by rw [← hS_a]; simp
    have huS : u ∈ S := by rw [← hS_a]; simp
    have hvS : v ∈ S := by rw [← hS_a]; simp
    set ga := Nat.gcd n (Nat.gcd (u - a1).val (v - a1).val)
    set gb := Nat.gcd n (Nat.gcd (u - a0).val (v - a0).val)
    set ma := n / ga
    set mb := n / gb
    by_cases hma : ma ≠ 7 ∧ ma ≠ 8 ∧ ma ≠ 12
    · exact stab_of_three_subset hn a1 u v ha1S huS hvS ha1u ha1v huv h2ua1 h2va1 h2vu hma
    · by_cases hmb : mb ≠ 7 ∧ mb ≠ 8 ∧ mb ≠ 12
      · exact stab_of_three_subset hn a0 u v ha0S huS hvS ha0u ha0v huv h2ua0 h2va0 h2vu hmb
      · have hma_c : ma = 7 ∨ ma = 8 ∨ ma = 12 := by tauto
        have hmb_c : mb = 7 ∨ mb = 8 ∨ mb = 12 := by tauto
        have hpa := three_subset_params hn a1 u v ha1u ha1v huv h2ua1 h2va1 h2vu
        have hpb := three_subset_params hn a0 u v ha0u ha0v huv h2ua0 h2va0 h2vu
        have hga_pos : 0 < ga := hpa.1
        have hgb_pos : 0 < gb := hpb.1
        have hna_eq : n = ga * ma := hpa.2.2.1
        have hnb_eq : n = gb * mb := hpb.2.2.1
        have hgcd_ab : Nat.gcd ga gb = 1 := gcd_pair_of_subsets hn h0 hgcd a0 a1 u v hS_a
        have hcop_ab : Nat.Coprime ga gb := hgcd_ab
        have hga_dvd_mb : ga ∣ mb := hcop_ab.dvd_of_dvd_mul_left (by rw [← hnb_eq, hna_eq]; exact dvd_mul_right ga ma)
        have hgb_dvd_ma : gb ∣ ma := hcop_ab.symm.dvd_of_dvd_mul_left (by rw [← hna_eq, hnb_eq]; exact dvd_mul_right gb mb)
        have hgagb_lt : ga * gb < n := by
          have hd : ∀ w : ZMod n, Nat.gcd n (Nat.gcd (u - w).val (v - w).val) ∣ (v - u).val := fun w => by
            simpa using dvd_val_sub (x := u - w) (y := v - w) (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
              ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
          have hd_a := hd a1
          have hd_b := hd a0
          have hmul_dvd : ga * gb ∣ (v - u).val := hcop_ab.mul_dvd_of_dvd_of_dvd hd_a hd_b
          have hvu_pos : 0 < (v - u).val := Nat.pos_of_ne_zero fun h =>
            huv (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)).symm
          exact lt_of_le_of_lt (Nat.le_of_dvd hvu_pos hmul_dvd) (ZMod.val_lt (v - u))
        have hn_cases : n = 7 ∨ n = 8 ∨ n = 12 ∨ n = 24 := by
          have hp : ∀ p, 2 ≤ p → ¬ (p ∣ ga ∧ p ∣ gb) := fun p hp h => by
            have := Nat.le_of_dvd one_pos (hgcd_ab ▸ Nat.dvd_gcd h.1 h.2); omega
          have := hp 2; have := hp 3; have := hp 7
          rcases hma_c with h | h | h <;> rcases hmb_c with h' | h' | h' <;> rw [h] at hna_eq hgb_dvd_ma <;>
            rw [h'] at hnb_eq hga_dvd_mb <;> have := Nat.le_of_dvd (by norm_num) hga_dvd_mb <;>
            interval_cases ga <;> omega
        rcases hn_cases with rfl | rfl | rfl | rfl
        · exact stab_of_check [903, 1419] (by decide +kernel) (by decide +kernel) hS4 h0
        · exact stab_of_check [1799, 9509, 2827] (by decide +kernel) (by decide +kernel) hS4 h0
        · exact stab_of_check [2404939, 127007, 2257447, 684199] (by decide +kernel) (by decide +kernel) hS4 h0
        · exact stab_n24 hS4 h0

end Mo337227

theorem OMA.solution : type_of% @OMA.S_mo_337227.main := by
  intro n hn S hS4
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hS_ne with ⟨s0, hs0⟩
  apply Mo337227.stab_shift s0
  refine Mo337227.reduce_gcd hn ?_ ?_ Mo337227.four_elem_reduced
  · rw [Finset.card_image_of_injective _ (sub_left_injective), hS4]
  · exact Finset.mem_image.mpr ⟨s0, hs0, sub_self s0⟩
