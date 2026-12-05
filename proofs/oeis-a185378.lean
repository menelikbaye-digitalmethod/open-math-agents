import OMAStatements.S_oeis_a185378

/-!
Proof of the closed form for OEIS A185378.

Write N = 2n and n = 2^t m with m odd. Counting necklaces through stabilizers, N times the number
of necklaces in a rotation-closed set is the sum of the stabilizer sizes, and a word with a
symmetry axis has as many axes as rotations fixing it. A word with a reflection axis through
beads (an even axis) and no axis through gaps (an odd axis) is counted once per even axis. A word
with both kinds of axes is fixed by an odd rotation, hence by the rotation by m (Bezout), and
conversely an even axis c together with period m gives the odd axis c + m. Shifting each even
axis to 0, the words symmetric about 0 number 2^(n+1), and those symmetric about 0 with period m
number 2^((m+1)/2), so 2n a(n) = n (2^(n+1) - 2^((m+1)/2)).
-/

namespace OMA.S_oeis_a185378

section
variable {N : ℕ}

/-- Symmetry of a word about the axis `c`. -/
def sym (c : ZMod N) (w : ZMod N → Bool) : Prop := ∀ i, w (c - i) = w i

theorem rot_rot (a b : ZMod N) (w : ZMod N → Bool) : rot a (rot b w) = rot (a + b) w := by
  funext i; simp [rot, add_assoc]

theorem rot_zero (w : ZMod N → Bool) : rot 0 w = w := by funext i; simp [rot]

theorem rot_comm (a b : ZMod N) (w : ZMod N → Bool) : rot a (rot b w) = rot b (rot a w) := by
  rw [rot_rot, rot_rot, add_comm]

theorem rot_inj (k : ZMod N) {v w : ZMod N → Bool} (h : rot k v = rot k w) : v = w := by
  have := congrArg (rot (-k)) h
  simpa [rot_rot, rot_zero] using this

theorem turned_iff [NeZero N] (w : ZMod N → Bool) :
    identicalWhenTurnedOver w ↔ ∃ c, sym c w := by
  unfold identicalWhenTurnedOver necklace turnOver sym
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun i => ?_⟩
    have := congrFun hk (-i)
    simpa [rot, add_comm, sub_eq_add_neg] using this
  · rintro ⟨c, hc⟩
    refine ⟨c, funext fun i => ?_⟩
    have := hc (-i)
    simp only [rot]
    rw [← this]; congr 1; ring

theorem cut_iff (w : ZMod N → Bool) :
    cutsToPalindrome w ↔ ∃ s, sym (s + s - 1) w := by
  unfold cutsToPalindrome sym
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, fun i => ?_⟩
    have := hs (i - s)
    rw [show s + (i - s) = i by ring, show s - 1 - (i - s) = s + s - 1 - i by ring] at this
    exact this.symm
  · rintro ⟨s, hs⟩
    refine ⟨s, fun j => ?_⟩
    have := hs (s + j)
    rw [show s + s - 1 - (s + j) = s - 1 - j by ring] at this
    exact this.symm

theorem sym_rot (c k : ZMod N) (w : ZMod N → Bool) : sym c (rot k w) ↔ sym (c + k + k) w := by
  unfold sym rot
  constructor
  · intro h i
    have := h (i - k)
    rw [show c - (i - k) + k = c + k + k - i by ring, show i - k + k = i by ring] at this
    exact this
  · intro h i
    have := h (i + k)
    rw [show c + k + k - (i + k) = c - i + k by ring] at this
    exact this

end

section
variable {N : ℕ} [NeZero N]

instance (c : ZMod N) (w : ZMod N → Bool) : Decidable (sym c w) := by
  unfold sym; infer_instance

/-- The rotations fixing `w`. -/
def stab (w : ZMod N → Bool) : Finset (ZMod N) := Finset.univ.filter (fun k => rot k w = w)

/-- The symmetry axes of `w`. -/
def axes (w : ZMod N → Bool) : Finset (ZMod N) := Finset.univ.filter (fun c => sym c w)

theorem mem_necklace {v w : ZMod N → Bool} : v ∈ necklace w ↔ ∃ k, rot k w = v := by
  simp [necklace]

theorem self_mem_necklace (w : ZMod N → Bool) : w ∈ necklace w :=
  mem_necklace.2 ⟨0, rot_zero w⟩

theorem necklace_rot (k : ZMod N) (w : ZMod N → Bool) : necklace (rot k w) = necklace w := by
  ext v; simp only [mem_necklace]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j + k, (rot_rot _ _ _).symm⟩
  · rintro ⟨j, rfl⟩; exact ⟨j - k, by rw [rot_rot]; congr 1; ring⟩

theorem necklace_eq_iff {v w : ZMod N → Bool} : necklace v = necklace w ↔ v ∈ necklace w := by
  constructor
  · intro h; rw [← h]; exact self_mem_necklace v
  · intro h; obtain ⟨k, rfl⟩ := mem_necklace.1 h; exact necklace_rot k w

theorem stab_rot (k : ZMod N) (w : ZMod N → Bool) : stab (rot k w) = stab w := by
  ext j; simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rot_comm]
  exact ⟨rot_inj k, fun h => by rw [h]⟩

/-- Orbit-stabilizer for the rotations. -/
theorem card_necklace_mul_stab (w : ZMod N → Bool) : (necklace w).card * (stab w).card = N := by
  have h := Finset.card_eq_sum_card_image (fun k : ZMod N => rot k w) Finset.univ
  rw [Finset.card_univ, ZMod.card] at h
  refine Eq.trans ?_ h.symm
  rw [necklace, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨k0, -, rfl⟩ := Finset.mem_image.1 hv
  refine Finset.card_nbij' (fun k => k + k0) (fun k => k - k0) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [stab, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk ⊢
    rw [add_comm, ← rot_rot, hk]
  · intro k hk
    simp only [stab, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk ⊢
    apply rot_inj k0
    rw [rot_rot, show k0 + (k - k0) = k by ring, hk]
  · intro k _; simp
  · intro k _; simp

theorem card_axes (w : ZMod N → Bool) {c0 : ZMod N} (h0 : sym c0 w) :
    (axes w).card = (stab w).card := by
  refine Finset.card_nbij' (fun c => c - c0) (fun k => k + c0) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [axes, stab, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hc ⊢
    unfold sym at *
    funext i; simp only [rot]
    have := hc (c0 - i)
    rw [show c - (c0 - i) = i + (c - c0) by ring, h0] at this
    exact this
  · intro k hk
    simp only [axes, stab, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hk ⊢
    unfold sym at *
    intro i
    have := congrFun hk (c0 - i)
    simp only [rot] at this
    rw [show c0 - i + k = k + c0 - i by ring, h0] at this
    exact this
  · intro c _; simp
  · intro k _; simp

/-- Counting orbits of a rotation-closed set through stabilizers. -/
theorem orbit_count (S : Finset (ZMod N → Bool)) (hS : ∀ w ∈ S, ∀ k, rot k w ∈ S) :
    N * (S.image necklace).card = ∑ w ∈ S, (stab w).card := by
  rw [mul_comm, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_image' (fun w => (stab w).card) fun c hc => ?_
  have hfib : S.filter (fun x => necklace x = necklace c) = necklace c := by
    ext x
    simp only [Finset.mem_filter, necklace_eq_iff]
    constructor
    · exact fun h => h.2
    · intro h
      obtain ⟨k, rfl⟩ := mem_necklace.1 h
      exact ⟨hS c hc k, h⟩
  rw [hfib]
  refine Eq.trans (card_necklace_mul_stab c).symm ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨k, rfl⟩ := mem_necklace.1 hx
  rw [stab_rot]

end

section
variable {N : ℕ} [NeZero N]

/-- The rotations fixing `w`, as an additive subgroup. -/
def stabSub (w : ZMod N → Bool) : AddSubgroup (ZMod N) where
  carrier := {k | rot k w = w}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [add_comm, ← rot_rot, ha, hb]
  zero_mem' := rot_zero w
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← ha]
    rw [rot_rot, neg_add_cancel, rot_zero]

theorem rot_of_sym {c c' : ZMod N} {w : ZMod N → Bool} (h : sym c w) (h' : sym c' w) :
    rot (c' - c) w = w := by
  funext i; simp only [rot]
  have := h' (c - i)
  rw [show c' - (c - i) = i + (c' - c) by ring, h] at this
  exact this

theorem sym_of_rot {c k : ZMod N} {w : ZMod N → Bool} (h : sym c w) (hk : rot k w = w) :
    sym (c + k) w := by
  intro i
  have := congrFun hk (c - i)
  simp only [rot] at this
  rw [show c - i + k = c + k - i by ring, h] at this
  exact this

/-- A rotation by `k` with `gcd(k, N)` dividing `m` forces period `m`. -/
theorem rot_m (w : ZMod N → Bool) (k : ZMod N) (hk : rot k w = w) (m : ℕ)
    (hm : Nat.gcd k.val N ∣ m) : rot (m : ZMod N) w = w := by
  have hmem : k ∈ stabSub w := hk
  obtain ⟨q, hq⟩ := hm
  have hb := Nat.gcd_eq_gcd_ab k.val N
  have hcast : ((Nat.gcd k.val N : ℤ) : ZMod N) = k * (k.val.gcdA N : ZMod N) := by
    rw [hb]; push_cast; rw [ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
  have : (m : ZMod N) = ((k.val.gcdA N * q : ℤ)) • k := by
    rw [zsmul_eq_mul, hq]; push_cast
    have h2 : ((Nat.gcd k.val N : ℕ) : ZMod N) = k * (k.val.gcdA N : ZMod N) := by
      exact_mod_cast hcast
    rw [h2]; ring
  have : (m : ZMod N) ∈ stabSub w := by rw [this]; exact AddSubgroup.zsmul_mem _ hmem _
  exact this

end

/-- Folding `ZMod M` onto `0..M/2`. -/
def fold {M : ℕ} (r : ZMod M) : ℕ := min r.val (M - r.val)

theorem fold_neg {M : ℕ} [NeZero M] (r : ZMod M) : fold (-r) = fold r := by
  unfold fold
  rw [ZMod.neg_val]
  split_ifs with h
  · subst h; simp
  · have := r.val_lt; omega

theorem fold_le {M : ℕ} [NeZero M] (r : ZMod M) : fold r ≤ M / 2 := by
  unfold fold; have := r.val_lt; omega

theorem fold_natCast {M : ℕ} [NeZero M] (k : ℕ) (hk : k ≤ M / 2) : fold (k : ZMod M) = k := by
  unfold fold
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

section
variable {N : ℕ} [NeZero N]

theorem per_mul {M : ℕ} {w : ZMod N → Bool} (hp : ∀ i, w (i + M) = w i) (y : ZMod N) (q : ℕ) :
    w (y + (M : ZMod N) * q) = w y := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hp, ih]

theorem fold_eval {M : ℕ} [NeZero M] (hMN : M ∣ N) {w : ZMod N → Bool} (hs : sym 0 w)
    (hp : ∀ i, w (i + M) = w i) (x : ZMod N) :
    w ((fold (ZMod.castHom hMN (ZMod M) x) : ℕ) : ZMod N) = w x := by
  have hr : (ZMod.castHom hMN (ZMod M) x).val = x.val % M := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hx : x = ((x.val % M : ℕ) : ZMod N) + (M : ZMod N) * ((x.val / M : ℕ) : ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.mod_add_div x.val M]
    push_cast; ring
  have hwx : w x = w ((x.val % M : ℕ) : ZMod N) := by
    conv_lhs => rw [hx]
    exact per_mul hp _ _
  rw [hwx]
  unfold fold; rw [hr]
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hlt : x.val % M < M := Nat.mod_lt _ hM
  rcases le_total (x.val % M) (M - x.val % M) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.cast_sub hlt.le]
    rw [show (M : ZMod N) - ((x.val % M : ℕ) : ZMod N) = -((x.val % M : ℕ) : ZMod N) + M by ring,
      hp]
    have := hs ((x.val % M : ℕ) : ZMod N)
    rwa [zero_sub] at this

theorem card_sym_per {M : ℕ} [NeZero M] (hMN : M ∣ N) :
    (Finset.univ.filter (fun w : ZMod N → Bool => sym 0 w ∧ ∀ i, w (i + M) = w i)).card =
      2 ^ (M / 2 + 1) := by
  have hcard : (Finset.univ : Finset (Fin (M / 2 + 1) → Bool)).card = 2 ^ (M / 2 + 1) := by
    simp
  rw [← hcard]
  refine Finset.card_nbij' (fun w k => w ((k : ℕ) : ZMod N))
    (fun v x => v ⟨fold (ZMod.castHom hMN (ZMod M) x), Nat.lt_succ_of_le (fold_le _)⟩)
    ?_ ?_ ?_ ?_
  · intro w _; simp
  · intro v _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    constructor
    · intro i; simp only [zero_sub]; congr 1; ext; simp only [map_neg, fold_neg]
    · intro i; simp only [map_add, map_natCast, ZMod.natCast_self, add_zero]
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
    funext x
    exact fold_eval hMN hw.1 hw.2 x
  · intro v _
    funext k
    simp only [map_natCast]
    congr 1
    ext
    exact fold_natCast _ (Nat.le_of_lt_succ k.2)

end

section
variable {n : ℕ} [NeZero n]

/-- Parity of a position in `ZMod (2 * n)`. -/
def par (c : ZMod (2 * n)) : ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) c

theorem par_eq_val (c : ZMod (2 * n)) : par c = (c.val : ZMod 2) := by
  rw [par, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem par_add (a b : ZMod (2 * n)) : par (a + b) = par a + par b := map_add _ a b

theorem par_one : par (1 : ZMod (2 * n)) = 1 := by simp [par]

theorem par_two (k : ZMod (2 * n)) : par (k + k) = 0 := by
  rw [par_add]
  generalize par k = x
  revert x; decide

theorem par_cases (c : ZMod (2 * n)) : par c = 0 ∨ par c = 1 := by
  generalize par c = x
  revert x; decide

theorem even_of_par (c : ZMod (2 * n)) (h : par c = 0) : ∃ j, c = j + j := by
  rw [par_eq_val, ZMod.natCast_eq_zero_iff_even] at h
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [← ZMod.natCast_zmod_val c, hq]; push_cast; ring

theorem odd_of_par (c : ZMod (2 * n)) (h : par c = 1) : ∃ s, c = s + s - 1 := by
  rw [par_eq_val, ZMod.natCast_eq_one_iff_odd] at h
  obtain ⟨q, hq⟩ := h
  refine ⟨q + 1, ?_⟩
  rw [← ZMod.natCast_zmod_val c, hq]; push_cast; ring

theorem par_odd_form (s : ZMod (2 * n)) : par (s + s - 1) = 1 := by
  have : par (s + s - 1) = par (s + s) - par 1 := map_sub _ _ _
  rw [this, par_two, par_one]; decide

theorem card_par0 : (Finset.univ.filter (fun c : ZMod (2 * n) => par c = 0)).card = n := by
  have h1 : (Finset.univ.filter (fun c : ZMod (2 * n) => par c = 0)).card =
      (Finset.univ.filter (fun c : ZMod (2 * n) => ¬ par c = 0)).card := by
    refine Finset.card_nbij' (fun c => c + 1) (fun c => c - 1) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc ⊢
      rw [par_add, hc, par_one]; decide
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc ⊢
      have h' : par c = 1 := (par_cases c).resolve_left hc
      have : par (c - 1) = par c - par 1 := map_sub _ _ _
      rw [this, h', par_one]; decide
    · intro c _; simp
    · intro c _; simp
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod (2 * n)))) (fun c : ZMod (2 * n) => par c = 0)
  rw [Finset.card_univ, ZMod.card] at h2
  omega

theorem memS (w : ZMod (2 * n) → Bool) :
    (identicalWhenTurnedOver w ∧ ¬ cutsToPalindrome w) ↔
      (∃ c, sym c w) ∧ ∀ c, par c = 1 → ¬ sym c w := by
  rw [turned_iff, cut_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc hs => h2 ?_⟩
    obtain ⟨s, rfl⟩ := odd_of_par c hc
    exact ⟨s, hs⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨s, hs⟩
    exact h2 _ (par_odd_form s) hs

end

section
variable {n : ℕ} [NeZero n]

theorem fiber_iff (m : ℕ) (hm1 : par (m : ZMod (2 * n)) = 1)
    (hgcd : ∀ k : ZMod (2 * n), par k = 1 → Nat.gcd k.val (2 * n) ∣ m)
    (c : ZMod (2 * n)) (hc : par c = 0) (w : ZMod (2 * n) → Bool) :
    ((identicalWhenTurnedOver w ∧ ¬ cutsToPalindrome w) ∧ sym c w) ↔
      (sym c w ∧ ¬ sym (c + (m : ZMod (2 * n))) w) := by
  rw [memS]
  constructor
  · rintro ⟨⟨-, hodd⟩, hs⟩
    exact ⟨hs, hodd _ (by rw [par_add, hc, hm1, zero_add])⟩
  · rintro ⟨hs, hn⟩
    refine ⟨⟨⟨c, hs⟩, fun c2 hc2 hs2 => hn ?_⟩, hs⟩
    have hrot := rot_of_sym hs hs2
    have hpar : par (c2 - c) = 1 := by
      have : par (c2 - c) = par c2 - par c := map_sub _ _ _
      rw [this, hc2, hc, sub_zero]
    exact sym_of_rot hs (rot_m w _ hrot m (hgcd _ hpar))

theorem shift_card (m : ℕ) (c : ZMod (2 * n)) (hc : par c = 0) :
    (Finset.univ.filter (fun w : ZMod (2 * n) → Bool => sym c w ∧ ¬ sym (c + (m : ZMod (2 * n))) w)).card =
      (Finset.univ.filter (fun w : ZMod (2 * n) → Bool => sym 0 w ∧ ¬ sym (m : ZMod (2 * n)) w)).card := by
  obtain ⟨j, rfl⟩ := even_of_par c hc
  refine Finset.card_nbij' (fun w => rot j w) (fun w => rot (-j) w) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
    rw [sym_rot, sym_rot, show (0 : ZMod (2 * n)) + j + j = j + j by ring,
      show (m : ZMod (2 * n)) + j + j = j + j + m by ring]
    exact hw
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
    rw [sym_rot, sym_rot, show j + j + -j + -j = (0 : ZMod (2 * n)) by ring,
      show j + j + (m : ZMod (2 * n)) + -j + -j = m by ring]
    exact hw
  · intro w _; simp [rot_rot, rot_zero]
  · intro w _; simp [rot_rot, rot_zero]

theorem card_K (m : ℕ) [NeZero m] (hmN : m ∣ 2 * n) :
    (Finset.univ.filter (fun w : ZMod (2 * n) → Bool => sym 0 w ∧ ¬ sym (m : ZMod (2 * n)) w)).card =
      2 ^ (n + 1) - 2 ^ (m / 2 + 1) := by
  have hA : (Finset.univ.filter (fun w : ZMod (2 * n) → Bool => sym 0 w)).card = 2 ^ (n + 1) := by
    have := card_sym_per (N := 2 * n) (M := 2 * n) dvd_rfl
    rw [show 2 * n / 2 = n by omega] at this
    rw [← this]
    congr 1
    apply Finset.filter_congr
    intro w _
    simp [ZMod.natCast_self]
  have hB : (Finset.univ.filter (fun w : ZMod (2 * n) → Bool =>
      sym 0 w ∧ sym (m : ZMod (2 * n)) w)).card = 2 ^ (m / 2 + 1) := by
    rw [← card_sym_per (N := 2 * n) hmN]
    congr 1
    apply Finset.filter_congr
    intro w _
    constructor
    · rintro ⟨h0, hm⟩
      refine ⟨h0, fun i => ?_⟩
      have := hm (-i)
      rw [show (m : ZMod (2 * n)) - -i = i + m by ring] at this
      rw [this]
      have := h0 i
      rwa [zero_sub] at this
    · rintro ⟨h0, hp⟩
      refine ⟨h0, fun i => ?_⟩
      rw [show (m : ZMod (2 * n)) - i = -i + m by ring, hp]
      have := h0 i
      rwa [zero_sub] at this
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun w : ZMod (2 * n) → Bool => sym 0 w))
    (fun w : ZMod (2 * n) → Bool => sym (m : ZMod (2 * n)) w)
  rw [Finset.filter_filter, Finset.filter_filter, hA, hB] at hsplit
  omega

end

theorem main_proof (n : ℕ) [NeZero n] :
    a n = 2 ^ n - 2 ^ ((n - 2 ^ padicValNat 2 n) / 2 ^ (padicValNat 2 n + 1)) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  set t := padicValNat 2 n with ht
  have htd : 2 ^ t ∣ n := pow_padicValNat_dvd
  set m := n / 2 ^ t with hmdef
  have hnm : n = 2 ^ t * m := (Nat.mul_div_cancel' htd).symm
  have hmodd : ¬ 2 ∣ m := by
    rintro ⟨q, hq⟩
    apply pow_succ_padicValNat_not_dvd (p := 2) hn0
    rw [← ht, hnm, hq, pow_succ]
    exact ⟨q, by ring⟩
  have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hnm; exact hn0 hnm
  haveI : NeZero m := ⟨hm0⟩
  have hmN : m ∣ 2 * n := ⟨2 * 2 ^ t, by rw [hnm]; ring⟩
  have hm1 : par (m : ZMod (2 * n)) = 1 := by
    rw [par, map_natCast, ZMod.natCast_eq_one_iff_odd]
    exact Nat.odd_iff.2 (by omega)
  have hgcd : ∀ k : ZMod (2 * n), par k = 1 → Nat.gcd k.val (2 * n) ∣ m := by
    intro k hk
    rw [par_eq_val, ZMod.natCast_eq_one_iff_odd] at hk
    have hg : ¬ 2 ∣ Nat.gcd k.val (2 * n) := by
      intro h2
      have := dvd_trans h2 (Nat.gcd_dvd_left _ _)
      rw [← even_iff_two_dvd] at this
      exact (Nat.not_even_iff_odd.2 hk) this
    have hcop : Nat.Coprime (Nat.gcd k.val (2 * n)) (2 ^ (t + 1)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hg))
    apply hcop.dvd_of_dvd_mul_left
    have : 2 * n = 2 ^ (t + 1) * m := by rw [hnm, pow_succ]; ring
    rw [← this]
    exact Nat.gcd_dvd_right _ _
  -- the counting
  unfold a
  set S := Finset.univ.filter (fun w : ZMod (2 * n) → Bool =>
      identicalWhenTurnedOver w ∧ ¬ cutsToPalindrome w) with hS
  have hclosed : ∀ w ∈ S, ∀ k, rot k w ∈ S := by
    intro w hw k
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, memS] at hw ⊢
    obtain ⟨⟨c, hc⟩, hodd⟩ := hw
    refine ⟨⟨c - k - k, ?_⟩, fun c' hc' hs' => ?_⟩
    · rw [sym_rot, show c - k - k + k + k = c by ring]; exact hc
    · rw [sym_rot] at hs'
      refine hodd _ ?_ hs'
      rw [add_assoc, par_add, par_two, add_zero, hc']
  have h1 := orbit_count S hclosed
  have h2 : ∑ w ∈ S, (stab w).card = ∑ w ∈ S, (axes w).card := by
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, memS] at hw
    obtain ⟨⟨c, hc⟩, -⟩ := hw
    exact (card_axes w hc).symm
  have h3 : ∑ w ∈ S, (axes w).card = ∑ c : ZMod (2 * n), (S.filter (fun w => sym c w)).card := by
    simp only [axes, Finset.card_filter]
    exact Finset.sum_comm
  have h4 : ∀ c : ZMod (2 * n), (S.filter (fun w => sym c w)).card =
      if par c = 0 then 2 ^ (n + 1) - 2 ^ (m / 2 + 1) else 0 := by
    intro c
    split_ifs with hc
    · rw [← card_K m hmN, ← shift_card m c hc, hS, Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro w _
      exact fiber_iff m hm1 hgcd c hc w
    · have hc1 : par c = 1 := (par_cases c).resolve_left hc
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, memS] at hw
      exact hw.2 c hc1
  have h5 : ∑ c : ZMod (2 * n), (S.filter (fun w => sym c w)).card =
      n * (2 ^ (n + 1) - 2 ^ (m / 2 + 1)) := by
    rw [Finset.sum_congr rfl fun c _ => h4 c, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      smul_eq_mul, card_par0, add_zero]
  rw [h2, h3, h5] at h1
  have hK : 2 * (S.image necklace).card = 2 ^ (n + 1) - 2 ^ (m / 2 + 1) := by
    have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have : n * (2 * (S.image necklace).card) = n * (2 ^ (n + 1) - 2 ^ (m / 2 + 1)) := by
      rw [← h1]; ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hE : (n - 2 ^ t) / 2 ^ (t + 1) = m / 2 := by
    have hpos : 0 < 2 ^ t := by positivity
    rw [hnm, show 2 ^ t * m - 2 ^ t = 2 ^ t * (m - 1) by rw [Nat.mul_sub_one], pow_succ,
      Nat.mul_div_mul_left _ _ hpos]
    have hm2 : m % 2 = 1 := Nat.two_dvd_ne_zero.1 hmodd
    clear_value m t
    omega
  rw [hE]
  rw [pow_succ, pow_succ] at hK
  omega

end OMA.S_oeis_a185378

theorem OMA.solution : type_of% @OMA.S_oeis_a185378.main :=
  @OMA.S_oeis_a185378.main_proof
