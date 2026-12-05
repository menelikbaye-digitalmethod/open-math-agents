import FormalConjectures.ErdosProblems.«785»

/-!
Erdős Problem 785 (Danzer).  Shortened from the proof credited to @OrangeHeadz, whose construction is
reused with changed parameters.

Put `a i = i + i! ^ 3`, `d t = a ((t + 2) ^ 2)`, `A = {a i}`, and let `B` be the union over `t` of the
`d t + t ^ 2 * c` below `d (t + 1) + d t`.
* Covering: for `d t + d (t + 1) ≤ n < d (t + 1) + d (t + 2)` some `i` in `[t + 1, t + 1 + (t + 1) ^ 2)`
  has the right residue modulo `(t + 1) ^ 2`, because `(t + 1) ^ 2 ∣ i! ^ 3`.
* Lower bound: covering alone gives `x ≤ A(x) B(x) + O(1)`; no lower count of `A` or `B` is needed.
* Upper bound: for `d (t + 1) ≤ x < d (t + 2)` we have `A(x) ≤ (t + 4) ^ 2`, and only two stages of `B`
  matter, so `B(x) ≤ x / t ^ 2 + 2 * d t + 2`; also `t ^ 4 * d t ≤ d (t + 1)`.

Reused from the incumbent (@OrangeHeadz): the sparse set `i +` (factorial term), the dense set as a union of
overlapping blocks of arithmetic progressions with slowly growing moduli, the covering argument by residues of
indices in a window that starts high enough for the modulus to divide the factorial term, locating `x` between
consecutive values of a strictly increasing sequence, the split of the upper count of `B` into an initial
interval plus two progressions, and the rapid growth of the sequence.  New here: square moduli (no `Nat.sqrt`),
progressions started at `d t`, the lower bound from covering, and the limit by continuity.
-/

open Filter Finset Pointwise

def a (i : ℕ) := i + i.factorial ^ 3
def A := Set.range a
def d (t : ℕ) := a ((t + 2) ^ 2)
def B := {b | ∃ t c, b = d t + t ^ 2 * c ∧ b < d (t + 1) + d t}

theorem m : StrictMono a := fun _ _ h =>
  add_lt_add_of_lt_of_le h (Nat.pow_le_pow_left (Nat.factorial_le h.le) 3)

theorem p (i) : 0 < a i := by unfold a; positivity

theorem D : StrictMono d := fun _ _ _ => m (by gcongr)

theorem S {f : ℕ → ℕ} (h : StrictMono f) {T x} (H : f T ≤ x) : ∃ t ≥ T, f t ≤ x ∧ x < f (t + 1) := by
  by_contra! k
  have l n : f (T + n) ≤ x := n.rec H fun _ => k _ (by omega)
  have := h.le_apply.trans (l (x + 1))
  omega

theorem C (n) (h : d 0 + d 1 ≤ n) : n ∈ A + B := by
  obtain ⟨t, _, h, k⟩ := S (f := fun t => d t + d (t + 1)) (fun _ _ h => add_lt_add (D h) (D (by simpa))) h
  have : t + 1 ≤ d t := by grind [d, a]
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (by omega : d (t + 1) + (t + 1) ≤ n)
  have := z.mod_lt (by positivity : 0 < (t + 1) ^ 2)
  have := z.div_add_mod ((t + 1) ^ 2)
  generalize z / (t + 1) ^ 2 = q, e : t + 1 + z % (t + 1) ^ 2 = i at *
  have : a i ≤ d t := m.monotone (by linarith [t.zero_le])
  obtain ⟨w, e⟩ := Nat.dvd_factorial (by simp : 0 < t + 1) (e ▸ Nat.le_add_right _ _)
  have : a i = i + (t + 1) ^ 2 * ((t + 1) * w ^ 3) := by rw [a, e]; ring
  refine ⟨a i, ⟨i, rfl⟩, _ - a i, ⟨t + 1, q - (t + 1) * w ^ 3, ?_, by omega⟩, Nat.add_sub_of_le (by omega)⟩
  rw [Nat.mul_sub]
  omega

theorem G (i) : (i + 1) ^ 2 * a i ≤ a (i + 1) := by
  unfold a
  rw [Nat.factorial_succ]
  nlinarith [Nat.mul_le_mul_left ((i + 1) ^ 2 * i) (pow_pos i.factorial_pos 3)]

theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.danzer := by
  have hA : 0 ∉ A := by grind [A, p]
  have hB : 0 ∉ B := by grind [B, p, d]
  refine ⟨A, B, Set.infinite_range_of_injective m.injective,
    Set.infinite_of_injective_forall_mem D.injective fun t => ⟨t, 0, rfl, Nat.lt_add_of_pos_left (p _)⟩, hA, hB, eventually_atTop.2 ⟨_, C⟩,
    tendsto_order.2 ⟨fun l h => ?_, fun r h => ?_⟩⟩ <;> unfold Erdos785.counting
  · filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_gt_atTop ((d 0 + d 1) / (1 - l))] with x hx k
    have := (Set.ncard_le_ncard (show ↑(Icc (d 0 + d 1) x) ⊆ A ∩ Set.Icc 1 x + B ∩ Set.Icc 1 x from fun n h => by
      obtain ⟨u, i, v, j, rfl⟩ := C n (mem_Icc.1 h).1
      exact ⟨u, ⟨i, by grind⟩, v, ⟨j, by grind⟩, rfl⟩)).trans Set.natCard_add_le
    simp [-coe_Icc] at this
    rify at this
    rw [div_lt_iff₀ (sub_pos.2 h)] at k
    rw [lt_div_iff₀ (mod_cast hx)]
    linarith
  · obtain ⟨T, H⟩ := eventually_atTop.1 ((((by fun_prop : Continuous fun y : ℝ =>
      (1 + 4 * y) ^ 2 * (1 + 4 * y ^ 2)).tendsto' 0 1 (by simp)).comp
      tendsto_inv_atTop_nhds_zero_nat).eventually_lt_const h)
    filter_upwards [eventually_ge_atTop (d (T + 2))] with x h
    obtain ⟨t, M, h, k⟩ := S (f := fun t => d (t + 1)) (fun _ _ _ => D (by simpa)) (T := T + 1) h
    obtain ⟨z, e⟩ := Nat.le.dest h
    refine ((div_le_iff₀ (mod_cast (p _).trans_le h)).2 ?_).trans_lt (H t (by omega))
    replace M : 0 < t := by omega
    have g : (t ^ 2) ^ 2 * d t ≤ d (t + 1) := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by ring_nf; omega) 2)).trans ((G _).trans (m.monotone (by ring_nf; omega)))
    have hA := Set.ncard_le_ncard (show A ∩ Set.Icc 1 x ⊆ ↑((range ((t + 4) ^ 2)).image a) by
      rintro _ ⟨⟨i, rfl⟩, _, h⟩
      grind [m.lt_iff_lt.1 (h.trans_lt k)])
    have hB := Set.ncard_le_ncard (show B ∩ Set.Icc 1 x ⊆ ↑(range (2 * d t) ∪
        (range (d (t + 1) / t ^ 2 + 1)).image (d t + t ^ 2 * ·) ∪
        (range (z / t ^ 2 + 1)).image (d (t + 1) + (t + 1) ^ 2 * ·)) by
      rintro _ ⟨⟨u, c, rfl, l⟩, _, h⟩
      have q y := Nat.le_div_iff_mul_le (pow_pos M 2) (x := c) (y := y)
      have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left t.le_succ 2)
      obtain g | rfl | rfl | g : u < t ∨ u = t ∨ u = t + 1 ∨ t + 2 ≤ u := by omega
      · grind [D.monotone g, D.monotone g.le]
      · grind
      · grind
      · grind [D.monotone g])
    rw [Set.ncard_coe_finset] at hA hB
    grw [card_image_le, card_range] at hA
    grw [card_union_le, card_union_le, card_image_le, card_image_le] at hB
    simp only [card_range] at hB
    dsimp
    field_simp
    norm_cast
    subst e
    grw [hA, hB]
    linarith [Nat.mul_le_mul_left ((t + 4) ^ 2 * t ^ 2) (add_le_add (add_le_add (Nat.mul_div_le (d (t + 1)) (t ^ 2))
      (Nat.mul_div_le z (t ^ 2))) (Nat.mul_le_mul_left (t ^ 2 * 2) (show 0 < d t from p _))),
      Nat.mul_le_mul_left ((t + 4) ^ 2 * 4) (g.trans h)]
