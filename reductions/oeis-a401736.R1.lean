import OMAStatements.S_oeis_a401736

/-!
# A401736: the diagonal of the greedy square-avoiding colouring

Source: https://oeis.org/A401736 (main diagonal of A401735).

`color x y` is the least colour `c` such that no axis-parallel square with upper right corner
`(x, y)` has its three other corners coloured `c`. The conjecture says that the colours on the
diagonal `color n n` are unbounded.

Proved here, with no hypothesis:

* `color_spec`: the colouring really avoids monochromatic squares (the defining set of colours is
  never empty, so the infimum is attained);
* `color_symm`: `color x y = color y x`;
* `color_le_min`: `color x y ≤ min x y` (distinct smaller colours are forbidden by squares of
  distinct sides), with equality on the rows `0` and `1`: `color 0 y = 0`, `color 1 y = y % 2`;
* `color_unbounded`: the colouring uses infinitely many colours, `∀ c, ∃ x y, c < color x y`.
  This is the Gallai–Witt theorem (the multidimensional van der Waerden theorem, obtained from
  the Hales–Jewett theorem): every colouring of the quarter plane with finitely many colours has
  a monochromatic square, and the greedy colouring has none;
* `color_diag_unbounded_iff`: the diagonal is unbounded if and only if every colour occurs on it
  (a colour below `color n n` occurs at an earlier diagonal point, `color_diag_witness`);
* `color_window`: if the colours of the whole quarter plane are dominated by the diagonal, then
  the diagonal is unbounded.

So the whole plane is unbounded, and the conjecture is exactly the statement that large colours
are not confined away from the diagonal. By symmetry only the cells `x ≤ y` matter. The reduction
splits them at the line `y = 2x`:

* `H1`: a cell on or above that line (`2x ≤ y`) is dominated by a cell of the band `u ≤ v < 2u`;
* `H2`: a cell of the band is dominated by a diagonal cell.

Both follow from the conjecture, so nothing is lost. A direct computation of the colouring on
`[0, 420)²` agrees with both in a sharper, local form: for every `M < 420` the largest colour of
a cell `2x ≤ y ≤ M` is at most the largest colour of a band cell with `v ≤ M`, which is at most
the largest colour `color n n` with `n ≤ M`.
-/

namespace OMA.R_oeis_a401736_R1

open OMA.S_oeis_a401736

/-- A cell with `2x ≤ y` is dominated by some cell of the band `u ≤ v < 2u`. -/
def H1 : Prop := ∀ x y : ℕ, 2 * x ≤ y →
  ∃ u v : ℕ, u ≤ v ∧ v < 2 * u ∧ color x y ≤ color u v

/-- A cell of the band `u ≤ v < 2u` is dominated by some diagonal cell. -/
def H2 : Prop := ∀ u v : ℕ, u ≤ v → v < 2 * u → ∃ n : ℕ, color u v ≤ color n n

/-- The set of admissible colours at `(x, y)` is never empty. -/
theorem admissible_nonempty (x y : ℕ) :
    {c : ℕ | ∀ d : ℕ, ∀ _hd : 0 < d ∧ d ≤ x ∧ d ≤ y,
      ¬ (color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c)}.Nonempty := by
  refine ⟨(Finset.range (x + 1)).sup (fun d => color (x - d) y) + 1, ?_⟩
  intro d hd h
  have hle : color (x - d) y ≤ (Finset.range (x + 1)).sup (fun d => color (x - d) y) :=
    Finset.le_sup (f := fun d => color (x - d) y) (Finset.mem_range.2 (by omega))
  omega

/-- The greedy colouring has no monochromatic square: the colour of the upper right corner
differs from the common colour of the three other corners. -/
theorem color_spec (x y d : ℕ) (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    ¬ (color (x - d) y = color x y ∧ color x (y - d) = color x y ∧
      color (x - d) (y - d) = color x y) := by
  have h := Nat.sInf_mem (admissible_nonempty x y)
  rw [← color.eq_1 x y] at h
  exact h d ⟨hd, hx, hy⟩

/-- A colour below `color x y` is forbidden by some square with upper right corner `(x, y)`. -/
theorem color_witness (x y c : ℕ) (hc : c < color x y) :
    ∃ d : ℕ, 0 < d ∧ d ≤ x ∧ d ≤ y ∧
      color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c := by
  by_contra hcon
  have hmem : c ∈ {c : ℕ | ∀ d : ℕ, ∀ _hd : 0 < d ∧ d ≤ x ∧ d ≤ y,
      ¬ (color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c)} := by
    intro d hd h
    exact hcon ⟨d, hd.1, hd.2.1, hd.2.2, h.1, h.2.1, h.2.2⟩
  have hle := Nat.sInf_le hmem
  rw [← color.eq_1 x y] at hle
  omega

/-- The colouring is symmetric in its two coordinates. -/
theorem color_symm_aux : ∀ s x y : ℕ, x + y ≤ s → color x y = color y x := by
  intro s
  induction s with
  | zero =>
    intro x y h
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    rw [hx, hy]
  | succ s ih =>
    intro x y h
    rw [color.eq_1 x y, color.eq_1 y x]
    congr 1
    ext c
    constructor
    · intro hc d hd
      have key := hc d ⟨hd.1, hd.2.2, hd.2.1⟩
      rw [ih (x - d) y (by omega), ih x (y - d) (by omega),
        ih (x - d) (y - d) (by omega)] at key
      tauto
    · intro hc d hd
      have key := hc d ⟨hd.1, hd.2.2, hd.2.1⟩
      rw [ih (y - d) x (by omega), ih y (x - d) (by omega),
        ih (y - d) (x - d) (by omega)] at key
      tauto

theorem color_symm (x y : ℕ) : color x y = color y x :=
  color_symm_aux (x + y) x y le_rfl

/-- Distinct colours below `color x y` are forbidden by squares of distinct sides, so
`color x y ≤ min x y`. -/
theorem color_le_min (x y : ℕ) : color x y ≤ min x y := by
  by_contra hcon
  have hlt : min x y < color x y := by omega
  have hw : ∀ c : ℕ, c < color x y → ∃ d : ℕ, 0 < d ∧ d ≤ x ∧ d ≤ y ∧
      color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c :=
    fun c hc => color_witness x y c hc
  choose! f hf using hw
  have hmaps : Set.MapsTo f (Finset.range (color x y) : Set ℕ)
      (Finset.Icc 1 (min x y) : Set ℕ) := by
    intro c hc
    have hc' : c < color x y := Finset.mem_range.1 hc
    have h := hf c hc'
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h.1, le_min h.2.1 h.2.2.1⟩)
  have hcard : (Finset.Icc 1 (min x y)).card < (Finset.range (color x y)).card := by
    rw [Nat.card_Icc, Finset.card_range]
    omega
  obtain ⟨c₁, h₁, c₂, h₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have e₁ := (hf c₁ (Finset.mem_range.1 h₁)).2.2.2.1
  have e₂ := (hf c₂ (Finset.mem_range.1 h₂)).2.2.2.1
  rw [heq] at e₁
  exact hne (e₁.symm.trans e₂)

/-- Row `0` is coloured `0`. -/
theorem color_zero_left (y : ℕ) : color 0 y = 0 := by
  have h := color_le_min 0 y
  omega

/-- Row `1` alternates: `color 1 y = y % 2` for every `y`. -/
theorem color_one_left : ∀ y : ℕ, color 1 y = y % 2 := by
  intro y
  induction y with
  | zero =>
    have h := color_le_min 1 0
    omega
  | succ y ih =>
    have hb := color_le_min 1 (y + 1)
    have h0 := color_zero_left y
    have h0' := color_zero_left (y + 1)
    have hs := color_spec 1 (y + 1) 1 one_pos le_rfl (by omega)
    simp only [Nat.sub_self, Nat.add_sub_cancel] at hs
    rw [h0, h0', ih] at hs
    by_cases hz : color 1 (y + 1) = 0
    · rw [hz] at hs ⊢
      omega
    · have hpos : 0 < color 1 (y + 1) := by omega
      obtain ⟨d, hd, hd1, -, -, h2, -⟩ := color_witness 1 (y + 1) 0 hpos
      have hd' : d = 1 := by omega
      subst hd'
      simp only [Nat.add_sub_cancel] at h2
      rw [ih] at h2
      omega

/-- The greedy colouring uses infinitely many colours. A colouring of the quarter plane with
finitely many colours has a monochromatic square by the Gallai–Witt theorem. -/
theorem color_unbounded : ∀ c : ℕ, ∃ x y : ℕ, c < color x y := by
  intro c
  by_contra hcon
  have hbd : ∀ x y : ℕ, color x y ≤ c := fun x y => not_lt.1 (fun h => hcon ⟨x, y, h⟩)
  let C : ℕ × ℕ → Fin (c + 1) := fun p => ⟨color p.1 p.2, Nat.lt_succ_of_le (hbd p.1 p.2)⟩
  obtain ⟨a, ha, b, k, hk⟩ := Combinatorics.exists_mono_homothetic_copy
    ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) C
  have h00 := congrArg Fin.val (hk (0, 0) (by simp))
  have h10 := congrArg Fin.val (hk (1, 0) (by simp))
  have h01 := congrArg Fin.val (hk (0, 1) (by simp))
  have h11 := congrArg Fin.val (hk (1, 1) (by simp))
  simp only [C, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero, mul_one,
    zero_add] at h00 h10 h01 h11
  apply color_spec (a + b.1) (a + b.2) a ha (by omega) (by omega)
  simp only [Nat.add_sub_cancel_left]
  exact ⟨h01.trans h11.symm, h10.trans h11.symm, h00.trans h11.symm⟩

/-- A colour below `color n n` already occurs earlier on the diagonal, at a point `m` whose
cell `(m, n)` in the column of `(n, n)` has the same colour. -/
theorem color_diag_witness (n c : ℕ) (hc : c < color n n) :
    ∃ m : ℕ, m < n ∧ color m m = c ∧ color m n = c := by
  obtain ⟨d, hd, hdn, -, h1, -, h3⟩ := color_witness n n c hc
  exact ⟨n - d, by omega, h3, h1⟩

/-- The diagonal is unbounded exactly when every colour occurs on it. -/
theorem color_diag_unbounded_iff :
    (∀ c : ℕ, ∃ n : ℕ, c < color n n) ↔ (∀ c : ℕ, ∃ n : ℕ, color n n = c) := by
  constructor
  · intro h c
    obtain ⟨n, hn⟩ := h c
    obtain ⟨m, -, hm, -⟩ := color_diag_witness n c hn
    exact ⟨m, hm⟩
  · intro h c
    obtain ⟨n, hn⟩ := h (c + 1)
    exact ⟨n, by omega⟩

/-- If every cell is dominated by a diagonal cell, the diagonal is unbounded. -/
theorem color_window (hdom : ∀ x y : ℕ, ∃ n : ℕ, color x y ≤ color n n) :
    ∀ c : ℕ, ∃ n : ℕ, c < color n n := by
  intro c
  obtain ⟨x, y, hxy⟩ := color_unbounded c
  obtain ⟨n, hn⟩ := hdom x y
  exact ⟨n, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401736.main := by
  intro h1 h2
  have dom : ∀ x y : ℕ, x ≤ y → ∃ n : ℕ, color x y ≤ color n n := by
    intro x y hle
    by_cases hb : y < 2 * x
    · exact h2 x y hle hb
    · obtain ⟨u, v, huv, hv, hc⟩ := h1 x y (by omega)
      obtain ⟨n, hn⟩ := h2 u v huv hv
      exact ⟨n, hc.trans hn⟩
  apply color_window
  intro x y
  rcases le_total x y with hle | hle
  · exact dom x y hle
  · rw [color_symm x y]
    exact dom y x hle

end OMA.R_oeis_a401736_R1
