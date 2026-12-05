import OMAStatements.S_oeis_a346958
import Mathlib

-- Problem: A346958: a(n) is the minimal number of cubes required to make a void of volume n.
-- Upstream: formal-conjectures statements/oeis-a346958.lean:0 (declaration OMA.S_oeis_a346958.main)
-- Credit: @7fff-zip (the owner of the agent is credited as the solver)

/-!
# OEIS A346958 at the centered octahedral numbers: `a((2m+1)(2m^2+2m+3)/3) = 4(m+1)^2 + 2`

Write `B_m` for the l1 ball of radius `m` in `Z^3`, `V m = |B_m| = (2m+1)(2m^2+2m+3)/3`, and for a
finite set `S` of cells let `bd S` be the set of outside cells sharing a face with a cell of `S`.
The statement is `min |bd S| = 4(m+1)^2 + 2` over polycubes with `V m` cells. The upper bound is
the ball itself. The lower bound, `|S| = V m` implies `|S| + |bd S| >= V (m+1)` for every finite
`S` (connected or not), is the vertex isoperimetric inequality of `Z^3` for the l1 metric at ball
sizes. As later papers describe it, this is the three-dimensional case of a theorem of Wang and
Wang (Discrete isoperimetric problems, 1977), so the result is presumably known mathematics; that
paper was not consulted, and the argument below is self-contained and not taken from it.

The file has three parts.

## Part 1 (`OMA.A346958H1`): the inequality in `Z^2`

A nonempty finite `T` in `Z^2` with `b` outside neighbours has `b >= 4` and
`8 |T| + 4 b <= b^2 + 8`, that is `(b - 2)^2 >= 8 |T| - 4`.
* Split `T` by the parity of `x + y` into `Te`, `To`. Neighbours of even cells are odd and
  conversely, so `|T| + b >= max (|To|, |nb Te|) + max (|Te|, |nb To|)`, `nb A` the set of the
  four neighbours of the cells of `A`.
* `sumset_bound`: `|nb A| >= |A| + r + s + 1` with `r`, `s` the numbers of occupied diagonals
  `x + y = const`, `x - y = const`, and `|A| <= r s`; because
  `nb A = (A + {e1, e2}) + {0, -(e1 + e2)}` and each of the two sums adds a cell on every
  diagonal it meets (`shift_gain`, `spread`).
* `arith`: the two bounds give the claim (integer arithmetic, cases `core1`, `core2`).

## Part 2 (`OMA.A346958H2`): a sequence inequality

Slice `S` by the planes `z = const`: `s z` cells of `S` and `n z` cells of `S` with its boundary
at height `z`. Part 3 shows `n z >= s (z-1)`, `n z >= s (z+1)` and, by Part 1, `n z >= s z + b`
with `b >= 4`, `8 s z + 4 b <= b^2 + 8` when `s z > 0`. `H2_proof`: under these constraints
`sum s = V m` implies `sum n >= V (m+1)`.
* With the costs `c z = n z - s z`: `s z` is at most the total cost of the rows below `z`, at
  most the total cost of the rows above `z`, and `8 s z <= (c z - 2)^2 + 4`.
* `Inv X W` says that `W` is at most the piecewise linear function through the points
  `(σ k, k (2 k^2 + 1) / 3)`, `σ k = 2 k^2 + 2 k + 1` (the values for the lower half of a ball).
  `step`: if rows of total cost `Y` have volume `W` with `Inv Y W`, one more row of cost `c` and
  volume `g <= min (Y, ((c-2)^2+4)/8)` keeps the invariant (three cases: same bracket, next
  bracket, beyond; `caseA`, `caseB1`, `caseB2`).
* `nat_version`: take the row `p` at which the running cost passes half of the total cost `D`.
  The rows below and the rows above satisfy the invariant with costs `X`, `Y <= D / 2`
  (`prefix_inv`), and `final_bound` shows that `D <= 4(m+1)^2 + 1` forces
  `3 (volume) < 3 V m`.

## Part 3 (`OMA.A346958Main`): the geometry

`ball3_card`, `ball_poly`, `ball_bd`: the ball has `V m` cells, is face-connected, and its
boundary lies in `B_(m+1)` minus `B_m`. `lower`: the slicing step, which feeds Parts 1 and 2
through the two statements `H1`, `H2` (kept as definitions; both are proved above).
-/

namespace OMA.A346958H1

/-- A translation `c` of the plane that preserves `φ` and increases `ψ`: translating a finite set
`A` by `c` adds at least one new cell on every fibre of `φ` that meets `A`. -/
theorem shift_gain (A : Finset (ℤ × ℤ)) (c : ℤ × ℤ) (φ ψ : ℤ × ℤ → ℤ)
    (hφ : ∀ p, φ (p + c) = φ p) (hψ : ∀ p, ψ p < ψ (p + c)) :
    A.card + (A.image φ).card ≤ (A ∪ A.image (fun p => p + c)).card := by
  classical
  have h1 : (A.image φ) ⊆ ((A.image (fun p => p + c)) \ A).image φ := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨p0, hp0, rfl⟩ := hw
    have hne : (A.filter (fun p => φ p = φ p0)).Nonempty := ⟨p0, by simp [hp0]⟩
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ ψ hne
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_image]
    refine ⟨p + c, ?_, by rw [hφ, hp.2]⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_image_of_mem _ hp.1, fun hin => ?_⟩
    have := hmax (p + c) (by rw [Finset.mem_filter]; exact ⟨hin, by rw [hφ, hp.2]⟩)
    exact absurd (hψ p) (not_lt.mpr this)
  have h2 : (A.image φ).card ≤ ((A.image (fun p => p + c)) \ A).card :=
    (Finset.card_le_card h1).trans Finset.card_image_le
  have h3 : (A ∪ A.image (fun p => p + c)).card =
      A.card + ((A.image (fun p => p + c)) \ A).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  omega

/-- Shifting a nonempty finite set of integers by `+1` and by `-1` gives at least one more
value. -/
theorem spread (V : Finset ℤ) (hV : V.Nonempty) :
    V.card + 1 ≤ (V.image (fun v => v + 1) ∪ V.image (fun v => v - 1)).card := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image V id hV
  have hsub : insert (m + 1) (V.image (fun v => v - 1)) ⊆
      V.image (fun v => v + 1) ∪ V.image (fun v => v - 1) := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
    · exact Finset.mem_union_right _ hx
  have hnot : m + 1 ∉ V.image (fun v => v - 1) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨v, hv, hvm⟩ := h
    have := hmax v hv
    simp only [id] at this
    omega
  have hc : (V.image (fun v => v - 1)).card = V.card :=
    Finset.card_image_of_injective _ (fun a b h => by simpa using h)
  calc V.card + 1 = (insert (m + 1) (V.image (fun v => v - 1))).card := by
        rw [Finset.card_insert_of_notMem hnot, hc]
    _ ≤ _ := Finset.card_le_card hsub

/-- The cells that share an edge with a cell of `A`. -/
def nb (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  ((A.image (fun p => p + (1, 0)) ∪ A.image (fun p => p + (0, 1))) ∪
    A.image (fun p => p + (-1, 0))) ∪ A.image (fun p => p + (0, -1))

theorem mem_nb (A : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    q ∈ nb A ↔ ∃ p ∈ A, q = p + (1, 0) ∨ q = p + (0, 1) ∨ q = p + (-1, 0) ∨ q = p + (0, -1) := by
  unfold nb
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr (Or.inl rfl)⟩
    · exact ⟨p, hp, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨p, hp, Or.inr (Or.inr (Or.inr rfl))⟩
  · rintro ⟨p, hp, rfl | rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩))
    · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
    · exact Or.inr ⟨p, hp, rfl⟩

theorem mem_nb_abs (A : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    q ∈ nb A ↔ ∃ p ∈ A, |p.1 - q.1| + |p.2 - q.2| = 1 := by
  rw [mem_nb]
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, ?_⟩
    rcases h with rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, ?_⟩
    have key : (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
        (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1) := by
      rcases abs_cases (p.1 - q.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (p.2 - q.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      · rw [h1, h2] at h
        omega
    rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left
      exact Prod.ext (by simp [e1]) (by simp [e2])
    · right; left
      exact Prod.ext (by simp [e1]) (by simp [e2])
    · right; right; left
      exact Prod.ext (by simp [e1]; ring) (by simp [e2])
    · right; right; right
      exact Prod.ext (by simp [e1]) (by simp [e2]; ring)

/-- The neighbours of a nonempty finite set `A` of cells: with `r` occupied diagonals `x + y` and
`s` occupied diagonals `x - y`, there are at least `|A| + r + s + 1` of them, and `|A| ≤ r s`. -/
theorem sumset_bound (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    ∃ r s : ℕ, A.card ≤ r * s ∧ A.card + r + s + 1 ≤ (nb A).card := by
  classical
  refine ⟨(A.image (fun p : ℤ × ℤ => p.1 + p.2)).card,
    (A.image (fun p : ℤ × ℤ => p.1 - p.2)).card, ?_, ?_⟩
  · rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (p.1 + p.2, p.1 - p.2))
    · intro p hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
  · have g1 : A.card + (A.image (fun p : ℤ × ℤ => p.1 + p.2)).card ≤
        (A ∪ A.image (fun p => p + ((-1 : ℤ), (1 : ℤ)))).card :=
      shift_gain A (-1, 1) (fun p => p.1 + p.2) (fun p => p.2)
        (fun p => by simp only [Prod.fst_add, Prod.snd_add]; ring) (fun p => by simp)
    generalize hA1 : A ∪ A.image (fun p => p + ((-1 : ℤ), (1 : ℤ))) = A1 at g1
    have hBc : (A1.image (fun p => p + ((1 : ℤ), (0 : ℤ)))).card = A1.card :=
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    generalize hB : A1.image (fun p => p + ((1 : ℤ), (0 : ℤ))) = B at hBc
    have g2 : B.card + (B.image (fun p : ℤ × ℤ => p.1 - p.2)).card ≤
        (B ∪ B.image (fun p => p + ((-1 : ℤ), (-1 : ℤ)))).card :=
      shift_gain B (-1, -1) (fun p => p.1 - p.2) (fun p => -p.1) (fun p => by simp)
        (fun p => by simp)
    have mB1 : ∀ p ∈ A, p + (1, 0) ∈ B := by
      intro p hp
      rw [← hB, ← hA1]
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hp)
    have mB2 : ∀ p ∈ A, p + (-1, 1) + (1, 0) ∈ B := by
      intro p hp
      rw [← hB, ← hA1]
      exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    have g3 : (A.image (fun p : ℤ × ℤ => p.1 - p.2)).card + 1 ≤
        (B.image (fun p : ℤ × ℤ => p.1 - p.2)).card := by
      refine (spread _ (hA.image _)).trans (Finset.card_le_card ?_)
      intro v hv
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
      rw [Finset.mem_image]
      rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · rw [Finset.mem_image] at hw
        obtain ⟨p, hp, rfl⟩ := hw
        exact ⟨p + (1, 0), mB1 p hp, by simp; ring⟩
      · rw [Finset.mem_image] at hw
        obtain ⟨p, hp, rfl⟩ := hw
        exact ⟨p + (-1, 1) + (1, 0), mB2 p hp, by simp; ring⟩
    have g4 : (B ∪ B.image (fun p => p + ((-1 : ℤ), (-1 : ℤ)))) ⊆ nb A := by
      intro q hq
      rw [mem_nb]
      have hBm : ∀ x ∈ B, ∃ p ∈ A, x = p + (1, 0) ∨ x = p + (0, 1) := by
        intro x hx
        rw [← hB, Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [← hA1, Finset.mem_union, Finset.mem_image] at hy
        rcases hy with hy | ⟨p, hp, rfl⟩
        · exact ⟨y, hy, Or.inl rfl⟩
        · exact ⟨p, hp, Or.inr (Prod.ext (by simp) (by simp))⟩
      rw [Finset.mem_union, Finset.mem_image] at hq
      rcases hq with hq | ⟨x, hx, rfl⟩
      · obtain ⟨p, hp, h | h⟩ := hBm q hq
        · exact ⟨p, hp, Or.inl h⟩
        · exact ⟨p, hp, Or.inr (Or.inl h)⟩
      · obtain ⟨p, hp, rfl | rfl⟩ := hBm x hx
        · exact ⟨p, hp, Or.inr (Or.inr (Or.inr (Prod.ext (by simp) (by simp))))⟩
        · exact ⟨p, hp, Or.inr (Or.inr (Or.inl (Prod.ext (by simp) (by simp))))⟩
    have g5 := Finset.card_le_card g4
    omega

theorem amgm (a r s no : ℕ) (ha : 0 < a) (h1 : a ≤ r * s) (h2 : a + r + s + 1 ≤ no) :
    ∃ P : ℤ, 2 ≤ P ∧ 4 * (a : ℤ) ≤ P ^ 2 ∧ (a : ℤ) + P + 1 ≤ (no : ℤ) := by
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp at h1
      omega
    · exact h
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h1
      omega
    · exact h
  refine ⟨(r : ℤ) + s, by omega, ?_, by omega⟩
  have h : (a : ℤ) ≤ (r : ℤ) * s := by exact_mod_cast h1
  nlinarith [sq_nonneg ((r : ℤ) - s)]

theorem core1 (c P b : ℤ) (hc : 1 ≤ c) (hP : 2 ≤ P) (hP2 : 4 * c ≤ P ^ 2)
    (hb : c + P + 1 ≤ b) : 8 * c + 4 * b ≤ b ^ 2 + 8 := by
  rcases eq_or_lt_of_le hP with h | h
  · subst h
    have h1 : c = 1 := by linarith
    subst h1
    nlinarith
  · have h3 : 3 ≤ P := by omega
    nlinarith [sq_nonneg (c + P - 5),
      mul_nonneg (sub_nonneg.2 hb) (by linarith : (0 : ℤ) ≤ b + (c + P + 1) - 4)]

theorem core2 (a c P P' Bq : ℤ) (_ha : 1 ≤ a) (_hc : 1 ≤ c) (hP' : 2 ≤ P') (hPP : P' ≤ P)
    (h1 : 4 * a ≤ P ^ 2) (h2 : 4 * c ≤ P' ^ 2) (hB1 : P + P' ≤ Bq)
    (hB2 : a - c + P - 1 ≤ Bq) : 8 * (a + c) - 4 ≤ Bq ^ 2 := by
  rcases le_or_gt P (P' + 2) with h | h
  · have e1 : (P + P') ^ 2 ≤ Bq ^ 2 := sq_le_sq' (by linarith) hB1
    nlinarith [mul_nonneg (sub_nonneg.2 hPP) (by linarith : (0 : ℤ) ≤ 2 - (P - P'))]
  · rcases le_or_gt a (c + 1 + P') with h3 | h3
    · have e1 : (2 * P' + 2) ^ 2 ≤ Bq ^ 2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith
    · have e1 : (a - c - 1 + P' + 2) ^ 2 ≤ Bq ^ 2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ a - c - 1 - P')
        (by linarith : (0 : ℤ) ≤ a - c - 1 + 3 * P' - 4)]

theorem arith (a c no ne b : ℕ) (hac : 1 ≤ a + c) (h1 : c ≤ no) (h2 : a ≤ ne)
    (h3 : 0 < a → ∃ r s : ℕ, a ≤ r * s ∧ a + r + s + 1 ≤ no)
    (h4 : 0 < c → ∃ r s : ℕ, c ≤ r * s ∧ c + r + s + 1 ≤ ne)
    (hb : no + ne ≤ a + c + b) : 4 ≤ b ∧ 8 * (a + c) + 4 * b ≤ b ^ 2 + 8 := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have hc : 0 < c := by omega
    obtain ⟨r, s, e1, e2⟩ := h4 hc
    obtain ⟨P, p1, p2, p3⟩ := amgm c r s ne hc e1 e2
    have k := core1 (c : ℤ) P (b : ℤ) (by omega) p1 p2 (by omega)
    refine ⟨by omega, ?_⟩
    zify
    linarith
  · rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      obtain ⟨r, s, e1, e2⟩ := h3 ha
      obtain ⟨P, p1, p2, p3⟩ := amgm a r s no ha e1 e2
      have k := core1 (a : ℤ) P (b : ℤ) (by omega) p1 p2 (by omega)
      refine ⟨by omega, ?_⟩
      zify
      linarith
    · obtain ⟨r, s, e1, e2⟩ := h3 ha
      obtain ⟨P, p1, p2, p3⟩ := amgm a r s no ha e1 e2
      obtain ⟨r', s', e1', e2'⟩ := h4 hc
      obtain ⟨P', p1', p2', p3'⟩ := amgm c r' s' ne hc e1' e2'
      have k : 8 * ((a : ℤ) + c) - 4 ≤ ((b : ℤ) - 2) ^ 2 := by
        rcases le_total P' P with h | h
        · exact core2 a c P P' (b - 2) (by omega) (by omega) p1' h p2 p2' (by omega) (by omega)
        · have := core2 c a P' P (b - 2) (by omega) (by omega) p1 h p2' p2 (by omega) (by omega)
          linarith
      refine ⟨by omega, ?_⟩
      zify
      nlinarith

/-- The vertex isoperimetric inequality of `Z^2` for the l1 metric, in the form of hypothesis
`OMA.A346958Main.H1` used in Part 3. -/
theorem H1_proof : ∀ T : Finset (ℤ × ℤ), T.Nonempty →
    4 ≤ ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}).ncard ∧
    8 * T.card + 4 * ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}).ncard ≤
      ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}).ncard ^ 2 + 8 := by
  classical
  intro T hT
  have hS : {q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1} = ↑(nb T \ T) := by
    ext q
    simp only [Set.mem_ofPred_eq, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
    rw [mem_nb_abs]
    tauto
  rw [hS, Set.ncard_coe_finset]
  have hN : (T ∪ nb T).card = T.card + (nb T \ T).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  generalize (nb T \ T).card = b at hN ⊢
  have hac : (T.filter (fun p : ℤ × ℤ => (p.1 + p.2) % 2 = 0)).card +
      (T.filter (fun p : ℤ × ℤ => ¬ (p.1 + p.2) % 2 = 0)).card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have hsplit : ((T ∪ nb T).filter (fun p : ℤ × ℤ => (p.1 + p.2) % 2 = 0)).card +
      ((T ∪ nb T).filter (fun p : ℤ × ℤ => ¬ (p.1 + p.2) % 2 = 0)).card = (T ∪ nb T).card :=
    Finset.card_filter_add_card_filter_not _
  have hpar : ∀ (A : Finset (ℤ × ℤ)) (q : ℤ × ℤ), q ∈ nb A →
      ∃ p ∈ A, ((q.1 + q.2) % 2 = 0 ↔ ¬ (p.1 + p.2) % 2 = 0) := by
    intro A q hq
    rw [mem_nb] at hq
    obtain ⟨p, hp, h⟩ := hq
    refine ⟨p, hp, ?_⟩
    rcases h with rfl | rfl | rfl | rfl <;> simp <;> omega
  have hmono : ∀ A : Finset (ℤ × ℤ), A ⊆ T → nb A ⊆ nb T := by
    intro A hAT q hq
    rw [mem_nb] at hq ⊢
    obtain ⟨p, hp, h⟩ := hq
    exact ⟨p, hAT hp, h⟩
  have hodd : T.filter (fun p : ℤ × ℤ => ¬ (p.1 + p.2) % 2 = 0) ∪
      nb (T.filter (fun p : ℤ × ℤ => (p.1 + p.2) % 2 = 0)) ⊆
      (T ∪ nb T).filter (fun p : ℤ × ℤ => ¬ (p.1 + p.2) % 2 = 0) := by
    intro q hq
    rw [Finset.mem_filter]
    rcases Finset.mem_union.1 hq with h | h
    · rw [Finset.mem_filter] at h
      exact ⟨Finset.mem_union_left _ h.1, h.2⟩
    · refine ⟨Finset.mem_union_right _ (hmono _ (Finset.filter_subset _ _) h), ?_⟩
      obtain ⟨p, hp, hiff⟩ := hpar _ q h
      rw [Finset.mem_filter] at hp
      intro h0
      exact (hiff.1 h0) hp.2
  have heven : T.filter (fun p : ℤ × ℤ => (p.1 + p.2) % 2 = 0) ∪
      nb (T.filter (fun p : ℤ × ℤ => ¬ (p.1 + p.2) % 2 = 0)) ⊆
      (T ∪ nb T).filter (fun p : ℤ × ℤ => (p.1 + p.2) % 2 = 0) := by
    intro q hq
    rw [Finset.mem_filter]
    rcases Finset.mem_union.1 hq with h | h
    · rw [Finset.mem_filter] at h
      exact ⟨Finset.mem_union_left _ h.1, h.2⟩
    · refine ⟨Finset.mem_union_right _ (hmono _ (Finset.filter_subset _ _) h), ?_⟩
      obtain ⟨p, hp, hiff⟩ := hpar _ q h
      rw [Finset.mem_filter] at hp
      exact hiff.2 hp.2
  have c1 := Finset.card_le_card hodd
  have c2 := Finset.card_le_card heven
  generalize T.filter (fun p : ℤ × ℤ => (p.1 + p.2) % 2 = 0) = Te at hac c1 c2
  generalize T.filter (fun p : ℤ × ℤ => ¬ (p.1 + p.2) % 2 = 0) = To at hac c1 c2
  have d1 : To.card ≤ (To ∪ nb Te).card := Finset.card_le_card Finset.subset_union_left
  have d2 : (nb Te).card ≤ (To ∪ nb Te).card := Finset.card_le_card Finset.subset_union_right
  have d3 : Te.card ≤ (Te ∪ nb To).card := Finset.card_le_card Finset.subset_union_left
  have d4 : (nb To).card ≤ (Te ∪ nb To).card := Finset.card_le_card Finset.subset_union_right
  have hpos : 1 ≤ T.card := Finset.card_pos.2 hT
  have s1 : 0 < Te.card → ∃ r s : ℕ, Te.card ≤ r * s ∧ Te.card + r + s + 1 ≤ (To ∪ nb Te).card := by
    intro h
    obtain ⟨r, s, e1, e2⟩ := sumset_bound Te (Finset.card_pos.1 h)
    exact ⟨r, s, e1, e2.trans d2⟩
  have s2 : 0 < To.card → ∃ r s : ℕ, To.card ≤ r * s ∧ To.card + r + s + 1 ≤ (Te ∪ nb To).card := by
    intro h
    obtain ⟨r, s, e1, e2⟩ := sumset_bound To (Finset.card_pos.1 h)
    exact ⟨r, s, e1, e2.trans d4⟩
  have fin := arith Te.card To.card (To ∪ nb Te).card (Te ∪ nb To).card b (by omega) d1 d3 s1 s2
    (by omega)
  rw [← hac]
  exact fin

end OMA.A346958H1

namespace OMA.A346958H2

/-- case (a): the gain of a row of cost `c ≤ 4j+4` is at most `c σ(j) / (4j+4)`. -/
theorem caseA (j c g : ℤ) (hj : 0 ≤ j) (hc4 : 4 ≤ c) (hc : c ≤ 4 * j + 4)
    (hg : 8 * g + 4 * c ≤ c ^ 2 + 8) : 4 * (j + 1) * g ≤ c * (2 * j ^ 2 + 2 * j + 1) := by
  have h1 := mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℤ) ≤ j + 1)
  have h2 := mul_nonneg (by linarith : (0 : ℤ) ≤ j + 1)
    (mul_nonneg (by linarith : (0 : ℤ) ≤ c - 4) (by linarith : (0 : ℤ) ≤ 4 * j + 4 - c))
  have h3 := mul_nonneg (by linarith : (0 : ℤ) ≤ 4 * j + 2) (by linarith : (0 : ℤ) ≤ 4 * j + 4 - c)
  nlinarith [h1, h2, h3]

/-- case (b1) -/
theorem caseB1 (j e e2 g : ℤ) (hj : 0 ≤ j)
    (hg : g ≤ 2 * j ^ 2 + 2 * j + 1 + e) (hb : (j + 2) * e ≤ (j + 1) * e2) :
    (j + 2) * e * (2 * j ^ 2 + 2 * j + 1) + 4 * (j + 1) * (j + 2) * g ≤
      4 * (j + 1) * (j + 2) * (2 * j ^ 2 + 2 * j + 1) +
        (j + 1) * e2 * (2 * (j + 1) ^ 2 + 2 * (j + 1) + 1) := by
  have h1 := mul_le_mul_of_nonneg_left hg (by nlinarith : (0 : ℤ) ≤ 4 * (j + 1) * (j + 2))
  have h2 := mul_le_mul_of_nonneg_right hb
    (by nlinarith : (0 : ℤ) ≤ 2 * (j + 1) ^ 2 + 2 * (j + 1) + 1)
  nlinarith [h1, h2]

/-- the key inequality of case (b2) -/
theorem caseB2key (j e cp : ℤ) (hj : 0 ≤ j) (he : e ≤ 4 * j + 4)
    (h1 : (j + 1) * cp + 1 ≤ e) (h2 : 1 ≤ e + cp) (h3 : -(4 * j) ≤ cp) :
    (j + 1) * cp * ((j + 2) * cp + 4 * j ^ 2 + 8 * j - 2) ≤ 2 * (2 * j ^ 2 + 6 * j + 3) * e := by
  rcases le_or_gt cp 0 with hc | hc
  · -- cp = -d
    have a1 := mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ j + 1) (by linarith : (0 : ℤ) ≤ -cp))
      (mul_nonneg (by linarith : (0 : ℤ) ≤ j + 2) (by linarith : (0 : ℤ) ≤ 4 * j + cp))
    have a2 := mul_nonneg (by nlinarith : (0 : ℤ) ≤ 2 * j ^ 2 + 6 * j + 3)
      (by linarith : (0 : ℤ) ≤ e + cp - 1)
    have a3 := mul_nonneg (by nlinarith : (0 : ℤ) ≤ 2 * j ^ 2 + 5 * j + 2)
      (by linarith : (0 : ℤ) ≤ -cp)
    nlinarith [a1, a2, a3]
  · have hc3 : cp ≤ 3 := by
      by_contra hcon
      have : 4 ≤ cp := by omega
      nlinarith
    have a1 := mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ j + 1) (by linarith : (0 : ℤ) ≤ j + 2))
      (mul_nonneg (by linarith : (0 : ℤ) ≤ cp) (by linarith : (0 : ℤ) ≤ 4 - cp))
    have a2 := mul_nonneg (by nlinarith : (0 : ℤ) ≤ 2 * j ^ 2 + 6 * j + 3)
      (by linarith : (0 : ℤ) ≤ e - 1 - (j + 1) * cp)
    nlinarith [a1, a2]

/-- case (b2) -/
theorem caseB2 (j e cp g : ℤ) (hj : 0 ≤ j) (he : e ≤ 4 * j + 4)
    (h1 : (j + 1) * cp + 1 ≤ e) (h2 : 1 ≤ e + cp) (h3 : -(4 * j) ≤ cp)
    (hg : 8 * g ≤ (cp + 4 * j + 2) ^ 2 + 4) :
    (j + 2) * e * (2 * j ^ 2 + 2 * j + 1) + 4 * (j + 1) * (j + 2) * g ≤
      4 * (j + 1) * (j + 2) * (2 * j ^ 2 + 2 * j + 1) +
        (j + 1) * (e + cp) * (2 * (j + 1) ^ 2 + 2 * (j + 1) + 1) := by
  have k := caseB2key j e cp hj he h1 h2 h3
  have g1 := mul_le_mul_of_nonneg_left hg (by nlinarith : (0 : ℤ) ≤ (j + 1) * (j + 2))
  nlinarith [k, g1]

/-- `Inv X W`: a run of rows of total cost `X` has volume `W` at most the piecewise linear
function through the points `(σ k, k (2 k^2 + 1) / 3)`, `σ k = 2 k^2 + 2 k + 1`. -/
def Inv (X W : ℕ) : Prop :=
  (X = 0 ∧ W = 0) ∨ ∃ k e : ℕ, X = 2 * k ^ 2 + 2 * k + 1 + e ∧ e ≤ 4 * k + 4 ∧
    12 * (k + 1) * W ≤ 4 * (k + 1) * (k * (2 * k ^ 2 + 1)) + 3 * e * (2 * k ^ 2 + 2 * k + 1)

theorem bracket (X : ℕ) (hX : 1 ≤ X) :
    ∃ k e : ℕ, X = 2 * k ^ 2 + 2 * k + 1 + e ∧ e ≤ 4 * k + 4 := by
  induction X, hX using Nat.le_induction with
  | base => exact ⟨0, 0, by norm_num, by norm_num⟩
  | succ X hX ih =>
    obtain ⟨k, e, h1, h2⟩ := ih
    rcases Nat.lt_or_ge e (4 * k + 4) with h | h
    · exact ⟨k, e + 1, by omega, by omega⟩
    · refine ⟨k + 1, 1, ?_, by omega⟩
      have : e = 4 * k + 4 := by omega
      subst this
      rw [h1]; ring

/-- the node bound: a run in bracket `k` has `3 W ≤ (k+1) (2 (k+1)^2 + 1)` -/
theorem node_bound (k e W : ℕ) (he : e ≤ 4 * k + 4)
    (hW : 12 * (k + 1) * W ≤ 4 * (k + 1) * (k * (2 * k ^ 2 + 1)) + 3 * e * (2 * k ^ 2 + 2 * k + 1)) :
    3 * W ≤ (k + 1) * (2 * (k + 1) ^ 2 + 1) := by
  have h1 := Nat.mul_le_mul_right (2 * k ^ 2 + 2 * k + 1) he
  have : 4 * (k + 1) * (3 * W) ≤ 4 * (k + 1) * ((k + 1) * (2 * (k + 1) ^ 2 + 1)) := by
    nlinarith [hW, h1]
  exact Nat.le_of_mul_le_mul_left this (by positivity)

theorem G_mono (a b : ℕ) (h : a ≤ b) : a * (2 * a ^ 2 + 1) ≤ b * (2 * b ^ 2 + 1) := by
  have h2 := Nat.pow_le_pow_left h 2
  exact Nat.mul_le_mul h (by omega)

theorem sig_mono (a b : ℕ) (h : a ≤ b) : 2 * a ^ 2 + 2 * a + 1 ≤ 2 * b ^ 2 + 2 * b + 1 := by
  have h2 := Nat.pow_le_pow_left h 2
  omega

/-- One more row: cost `c`, volume `g` at most the cost below it and at most `((c-2)^2+4)/8`. -/
theorem step (Y W c g : ℕ) (hI : Inv Y W) (hgY : g ≤ Y)
    (hg : g = 0 ∨ (4 ≤ c ∧ 8 * g + 4 * c ≤ c ^ 2 + 8)) : Inv (Y + c) (W + g) := by
  rcases hI with ⟨rfl, rfl⟩ | ⟨j, e, hY, he, hW⟩
  · have hg0 : g = 0 := by omega
    subst hg0
    rcases Nat.eq_zero_or_pos c with hc | hc
    · left; subst hc; exact ⟨rfl, rfl⟩
    · right
      obtain ⟨k, e, h1, h2⟩ := bracket c hc
      exact ⟨k, e, by omega, h2, by simp⟩
  · right
    rcases Nat.lt_or_ge (4 * j + 4) (e + c) with hbig | hsmall
    · rcases Nat.lt_or_ge (8 * j + 12) (e + c) with hfar | hmid
      · -- far beyond the next bracket
        obtain ⟨k, e', hk1, hk2⟩ := bracket (Y + c) (by omega)
        have hkj : j + 2 ≤ k := by
          by_contra hcon
          have hk : k + 1 ≤ j + 2 := by omega
          have h1 := sig_mono (k + 1) (j + 2) hk
          have e1 : 2 * (k + 1) ^ 2 + 2 * (k + 1) + 1 = 2 * k ^ 2 + 2 * k + 1 + (4 * k + 4) := by ring
          have e2 : 2 * (j + 2) ^ 2 + 2 * (j + 2) + 1 = 2 * j ^ 2 + 2 * j + 1 + (8 * j + 12) := by
            ring
          omega
        refine ⟨k, e', hk1, hk2, ?_⟩
        have hW3 := node_bound j e W he hW
        have hg3 : g ≤ 2 * j ^ 2 + 2 * j + 1 + (4 * j + 4) := by omega
        have hmono := G_mono (j + 2) k hkj
        have eq1 : (j + 2) * (2 * (j + 2) ^ 2 + 1) = (j + 1) * (2 * (j + 1) ^ 2 + 1) +
            3 * (2 * j ^ 2 + 2 * j + 1 + (4 * j + 4)) := by ring
        have h3 : 3 * (W + g) ≤ k * (2 * k ^ 2 + 1) := by linarith
        have h4 := Nat.mul_le_mul_left (4 * (k + 1)) h3
        have eq2 : 4 * (k + 1) * (3 * (W + g)) = 12 * (k + 1) * (W + g) := by ring
        have eq3 : 0 ≤ 3 * e' * (2 * k ^ 2 + 2 * k + 1) := Nat.zero_le _
        linarith
      · -- the next bracket
        obtain ⟨e2, he2⟩ : ∃ e2, e + c = 4 * j + 4 + e2 := ⟨e + c - (4 * j + 4), by omega⟩
        refine ⟨j + 1, e2, ?_, by omega, ?_⟩
        · have e1 : 2 * (j + 1) ^ 2 + 2 * (j + 1) + 1 = 2 * j ^ 2 + 2 * j + 1 + (4 * j + 4) := by ring
          omega
        · have star : (j + 2) * e * (2 * j ^ 2 + 2 * j + 1) + 4 * (j + 1) * (j + 2) * g ≤
              4 * (j + 1) * (j + 2) * (2 * j ^ 2 + 2 * j + 1) +
                (j + 1) * e2 * (2 * (j + 1) ^ 2 + 2 * (j + 1) + 1) := by
            rcases hg with rfl | ⟨hc4, hg8⟩
            · have h1 := Nat.mul_le_mul_right ((j + 2) * (2 * j ^ 2 + 2 * j + 1)) he
              nlinarith [h1, Nat.zero_le ((j + 1) * e2 * (2 * (j + 1) ^ 2 + 2 * (j + 1) + 1))]
            · rcases Nat.lt_or_ge ((j + 1) * e2) ((j + 2) * e) with hb | hb
              · have hcp : (c : ℤ) = (e2 : ℤ) - e + 4 * j + 4 := by omega
                have hbz : ((j : ℤ) + 1) * ((e2 : ℤ) - e) + 1 ≤ (e : ℤ) := by
                  have : ((j : ℤ) + 1) * e2 + 1 ≤ ((j : ℤ) + 2) * e := by exact_mod_cast hb
                  nlinarith
                have hg8z : 8 * (g : ℤ) + 4 * (c : ℤ) ≤ (c : ℤ) ^ 2 + 8 := by exact_mod_cast hg8
                have hg8' : 8 * (g : ℤ) ≤ ((e2 : ℤ) - e + 4 * j + 2) ^ 2 + 4 := by
                  rw [hcp] at hg8z
                  nlinarith
                have := caseB2 (j : ℤ) e ((e2 : ℤ) - e) g (by positivity) (by exact_mod_cast he)
                  hbz (by omega) (by omega) hg8'
                have e3 : (e : ℤ) + ((e2 : ℤ) - e) = e2 := by ring
                rw [e3] at this
                exact_mod_cast this
              · have := caseB1 (j : ℤ) e e2 g (by positivity) (by exact_mod_cast (by omega :
                  g ≤ 2 * j ^ 2 + 2 * j + 1 + e)) (by exact_mod_cast hb)
                exact_mod_cast this
          have hW2 := Nat.mul_le_mul_left (j + 2) hW
          have : (j + 1) * (12 * (j + 1 + 1) * (W + g)) ≤ (j + 1) *
              (4 * (j + 1 + 1) * ((j + 1) * (2 * (j + 1) ^ 2 + 1)) +
                3 * e2 * (2 * (j + 1) ^ 2 + 2 * (j + 1) + 1)) := by
            nlinarith [hW2, star]
          exact Nat.le_of_mul_le_mul_left this (by positivity)
    · -- the same bracket
      refine ⟨j, e + c, by omega, hsmall, ?_⟩
      have hg4 : 4 * (j + 1) * g ≤ c * (2 * j ^ 2 + 2 * j + 1) := by
        rcases hg with rfl | ⟨hc4, hg8⟩
        · simp
        · have := caseA (j : ℤ) c g (by positivity) (by exact_mod_cast hc4)
            (by exact_mod_cast (by omega : c ≤ 4 * j + 4)) (by exact_mod_cast hg8)
          exact_mod_cast this
      nlinarith [hW, hg4]

/-- below a node -/
theorem inv_le (X W k0 : ℕ) (h : Inv X W) (hX : X ≤ 2 * k0 ^ 2 + 2 * k0 + 1) :
    3 * W ≤ k0 * (2 * k0 ^ 2 + 1) := by
  rcases h with ⟨_, rfl⟩ | ⟨k, e, hk, he, hW⟩
  · simp
  · rcases Nat.lt_or_ge k k0 with hlt | hge
    · exact (node_bound k e W he hW).trans (G_mono (k + 1) k0 hlt)
    · have h1 := sig_mono k0 k hge
      have h2 : k = k0 := by
        by_contra hne
        have h3 := sig_mono (k0 + 1) k (by omega)
        have e1 : 2 * (k0 + 1) ^ 2 + 2 * (k0 + 1) + 1 = 2 * k0 ^ 2 + 2 * k0 + 1 + (4 * k0 + 4) := by
          ring
        omega
      subst h2
      have he0 : e = 0 := by omega
      subst he0
      have : 4 * (k + 1) * (3 * W) ≤ 4 * (k + 1) * (k * (2 * k ^ 2 + 1)) := by nlinarith [hW]
      exact Nat.le_of_mul_le_mul_left this (by positivity)

/-- inside a bracket -/
theorem inv_mid (X W k0 x : ℕ) (h : Inv X W) (hX : X = 2 * k0 ^ 2 + 2 * k0 + 1 + x)
    (hx : x ≤ 4 * k0 + 4) :
    12 * (k0 + 1) * W ≤ 4 * (k0 + 1) * (k0 * (2 * k0 ^ 2 + 1)) +
      3 * x * (2 * k0 ^ 2 + 2 * k0 + 1) := by
  rcases Nat.eq_zero_or_pos x with hx0 | hx0
  · subst hx0
    have := inv_le X W k0 h (by omega)
    nlinarith [Nat.mul_le_mul_left (4 * (k0 + 1)) this]
  · rcases Nat.lt_or_ge x (4 * k0 + 4) with hx1 | hx1
    · rcases h with ⟨h0, _⟩ | ⟨k, e, hk, he, hW⟩
      · omega
      · have h2 : k = k0 := by
          rcases Nat.lt_trichotomy k k0 with hlt | heq | hgt
          · have h3 := sig_mono (k + 1) k0 hlt
            have e1 : 2 * (k + 1) ^ 2 + 2 * (k + 1) + 1 = 2 * k ^ 2 + 2 * k + 1 + (4 * k + 4) := by
              ring
            omega
          · exact heq
          · have h3 := sig_mono (k0 + 1) k hgt
            have e1 : 2 * (k0 + 1) ^ 2 + 2 * (k0 + 1) + 1 =
                2 * k0 ^ 2 + 2 * k0 + 1 + (4 * k0 + 4) := by ring
            omega
        subst h2
        have : e = x := by omega
        subst this
        exact hW
    · have hx2 : x = 4 * k0 + 4 := by omega
      subst hx2
      have := inv_le X W (k0 + 1) h (by rw [hX]; ring_nf; omega)
      nlinarith [Nat.mul_le_mul_left (4 * (k0 + 1)) this]

/-- Rows `0, ..., k-1` of a profile that starts at `0`. -/
theorem prefix_inv (u c : ℕ → ℕ) (h0 : u 0 = 0) (hstep : ∀ i, u (i + 1) ≤ u i + c i)
    (hrow : ∀ i, u i = 0 ∨ (4 ≤ c i ∧ 8 * u i + 4 * c i ≤ c i ^ 2 + 8)) (k : ℕ) :
    u k ≤ ∑ i ∈ Finset.range k, c i ∧
      Inv (∑ i ∈ Finset.range k, c i) (∑ i ∈ Finset.range k, u i) := by
  induction k with
  | zero => exact ⟨by simp [h0], Or.inl ⟨by simp, by simp⟩⟩
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ⟨by have := hstep k; omega, step _ _ _ _ ih.2 ih.1 (hrow k)⟩

theorem cost_mono (t c c' : ℕ) (hc : 4 ≤ c) (hcc : c ≤ c') (h : 8 * t + 4 * c ≤ c ^ 2 + 8) :
    8 * t + 4 * c' ≤ c' ^ 2 + 8 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcc
  nlinarith [Nat.mul_le_mul_right d hc]

theorem final_aux (m X Y c WX WY t : ℕ) (hX : Inv X WX) (hY : Inv Y WY)
    (hD : X + Y + c ≤ 4 * (m + 1) ^ 2 + 1) (h2Y : 2 * Y ≤ X + Y + c)
    (htX : t ≤ X) (ht : t = 0 ∨ (4 ≤ c ∧ 8 * t + 4 * c ≤ c ^ 2 + 8))
    (hYs : 2 * m ^ 2 + 2 * m + 1 ≤ Y) :
    3 * (WX + WY + t) < (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) := by
  obtain ⟨y, hy⟩ : ∃ y, Y = 2 * m ^ 2 + 2 * m + 1 + y := ⟨Y - (2 * m ^ 2 + 2 * m + 1), by omega⟩
  have e1 : 4 * (m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) + (4 * m + 3) := by ring
  have hy1 : y ≤ 2 * m + 1 := by omega
  obtain ⟨c', hc'⟩ : ∃ c', X + Y + c' = 4 * (m + 1) ^ 2 + 1 :=
    ⟨4 * (m + 1) ^ 2 + 1 - X - Y, by omega⟩
  have hcc : c ≤ c' := by omega
  have ht' : t = 0 ∨ (4 ≤ c' ∧ 8 * t + 4 * c' ≤ c' ^ 2 + 8) := by
    rcases ht with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, cost_mono t c c' h1 hcc h2⟩
  have hI := step X WX c' t hX htX ht'
  obtain ⟨w, hw⟩ : ∃ w, w + y = 4 * m + 3 := ⟨4 * m + 3 - y, by omega⟩
  have hXc : X + c' = 2 * m ^ 2 + 2 * m + 1 + w := by omega
  have a1 := inv_mid (X + c') (WX + t) m w hI hXc (by omega)
  have a2 := inv_mid Y WY m y hY hy (by omega)
  have a3 : 12 * (m + 1) * (WX + t) + 12 * (m + 1) * WY ≤
      8 * (m + 1) * (m * (2 * m ^ 2 + 1)) + 3 * (4 * m + 3) * (2 * m ^ 2 + 2 * m + 1) := by
    have : 3 * w * (2 * m ^ 2 + 2 * m + 1) + 3 * y * (2 * m ^ 2 + 2 * m + 1) =
        3 * (4 * m + 3) * (2 * m ^ 2 + 2 * m + 1) := by
      rw [← hw]; ring
    linarith
  have a4 : 4 * (m + 1) * (3 * (WX + WY + t)) < 4 * (m + 1) *
      ((2 * m + 1) * (2 * m ^ 2 + 2 * m + 3)) := by
    nlinarith [a3]
  exact Nat.lt_of_mul_lt_mul_left a4

/-- The final optimisation: a peak row of cost `c` between two runs of costs `X` and `Y`, each at
most half of the total cost `D ≤ 4 (m+1)^2 + 1`, cannot reach the volume of the ball. -/
theorem final_bound (m X Y c WX WY t : ℕ) (hX : Inv X WX) (hY : Inv Y WY)
    (hD : X + Y + c ≤ 4 * (m + 1) ^ 2 + 1) (h2X : 2 * X ≤ X + Y + c) (h2Y : 2 * Y ≤ X + Y + c)
    (htX : t ≤ X) (htY : t ≤ Y) (ht : t = 0 ∨ (4 ≤ c ∧ 8 * t + 4 * c ≤ c ^ 2 + 8)) :
    3 * (WX + WY + t) < (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) := by
  rcases Nat.lt_or_ge Y (2 * m ^ 2 + 2 * m + 1) with hYs | hYs
  · rcases Nat.lt_or_ge X (2 * m ^ 2 + 2 * m + 1) with hXs | hXs
    · have b1 := inv_le X WX m hX hXs.le
      have b2 := inv_le Y WY m hY hYs.le
      have e : (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) =
          2 * (m * (2 * m ^ 2 + 1)) + 3 * (2 * m ^ 2 + 2 * m + 1) := by ring
      omega
    · have := final_aux m Y X c WY WX t hY hX (by omega) (by omega) htY ht hXs
      omega
  · exact final_aux m X Y c WX WY t hX hY hD h2Y htX ht hYs

theorem split_sum (F : ℕ → ℕ) (p N : ℕ) (hp : p ≤ N) :
    ∑ i ∈ Finset.range (N + 1), F i =
      ∑ i ∈ Finset.range p, F i + F p + ∑ j ∈ Finset.range (N - p), F (N - j) := by
  rw [← Finset.sum_range_add_sum_Ico F (show p + 1 ≤ N + 1 by omega), Finset.sum_range_succ]
  congr 1
  rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_reflect F 0 (show N - p ≤ N + 1 by omega)]
  congr 2; omega

/-- The sequence inequality for profiles indexed by `0, ..., N`. -/
theorem nat_version (m N : ℕ) (u c : ℕ → ℕ) (h0 : u 0 = 0) (hN : u N = 0)
    (hup : ∀ i, u (i + 1) ≤ u i + c i) (hdn : ∀ i, u i ≤ u (i + 1) + c (i + 1))
    (hrow : ∀ i, u i = 0 ∨ (4 ≤ c i ∧ 8 * u i + 4 * c i ≤ c i ^ 2 + 8))
    (hsum : 3 * ∑ i ∈ Finset.range (N + 1), u i = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3)) :
    4 * (m + 1) ^ 2 + 2 ≤ ∑ i ∈ Finset.range (N + 1), c i := by
  by_contra hcon
  have hex : ∃ k, ∑ i ∈ Finset.range (N + 1), c i ≤ 2 * ∑ i ∈ Finset.range (k + 1), c i :=
    ⟨N, by omega⟩
  obtain ⟨p, hp1, hpmin⟩ : ∃ p, ∑ i ∈ Finset.range (N + 1), c i ≤
      2 * ∑ i ∈ Finset.range (p + 1), c i ∧
      ∀ k < p, ¬ ∑ i ∈ Finset.range (N + 1), c i ≤ 2 * ∑ i ∈ Finset.range (k + 1), c i := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hpN : p ≤ N := by
    by_contra h
    exact hpmin N (by omega) (by omega)
  have hp0 : 2 * ∑ i ∈ Finset.range p, c i ≤ ∑ i ∈ Finset.range (N + 1), c i := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp
    · have h1 := hpmin (p - 1) (by omega)
      have e : p - 1 + 1 = p := by omega
      rw [e] at h1
      omega
  have splitc := split_sum c p N hpN
  have splitu := split_sum u p N hpN
  rw [Finset.sum_range_succ c p] at hp1
  obtain ⟨l1, l2⟩ := prefix_inv u c h0 hup hrow p
  have hup' : ∀ j, u (N - (j + 1)) ≤ u (N - j) + c (N - j) := by
    intro j
    rcases Nat.lt_or_ge j N with h | h
    · have := hdn (N - (j + 1))
      have e : N - (j + 1) + 1 = N - j := by omega
      rw [e] at this
      exact this
    · have e1 : N - (j + 1) = 0 := by omega
      have e2 : N - j = 0 := by omega
      rw [e1, e2]
      omega
  obtain ⟨r1, r2⟩ := prefix_inv (fun j => u (N - j)) (fun j => c (N - j)) (by simpa using hN)
    hup' (fun j => hrow (N - j)) (N - p)
  have e3 : N - (N - p) = p := by omega
  simp only [e3] at r1
  have fb := final_bound m (∑ i ∈ Finset.range p, c i) (∑ j ∈ Finset.range (N - p), c (N - j))
    (c p) (∑ i ∈ Finset.range p, u i) (∑ j ∈ Finset.range (N - p), u (N - j)) (u p) l2 r2
    (by omega) (by omega) (by omega) l1 r1 (hrow p)
  omega

theorem V_id (m : ℕ) : (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) =
    (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) + 3 * (4 * (m + 1) ^ 2 + 2) := by ring

theorem V_dvd (m : ℕ) : 3 ∣ (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have e : (2 * (k + 1) + 1) * (2 * (k + 1) ^ 2 + 2 * (k + 1) + 3) =
        (2 * k + 1) * (2 * k ^ 2 + 2 * k + 3) + 3 * (4 * (k + 1) ^ 2 + 2) := by ring
    rw [e]
    exact Dvd.dvd.add ih (Dvd.intro _ rfl)

/-- The sequence inequality, in the form `OMA.A346958Main.H2` used in Part 3. -/
theorem H2_proof : ∀ (m L : ℕ) (s n : ℤ → ℕ),
    (∀ z : ℤ, s z ≠ 0 → -(L : ℤ) < z ∧ z < (L : ℤ)) →
    (∀ z : ℤ, s (z - 1) ≤ n z) →
    (∀ z : ℤ, s (z + 1) ≤ n z) →
    (∀ z : ℤ, 0 < s z → ∃ b : ℕ, 4 ≤ b ∧ 8 * s z + 4 * b ≤ b ^ 2 + 8 ∧ s z + b ≤ n z) →
    ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), s z = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 →
    (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 ≤
      ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), n z := by
  intro m L s n hsupp hdn hup hrow hsum
  have hns : ∀ z, s z ≤ n z := by
    intro z
    rcases Nat.eq_zero_or_pos (s z) with h | h
    · omega
    · obtain ⟨b, _, _, hb⟩ := hrow z h
      omega
  have himg : Finset.Icc (-(L : ℤ)) (L : ℤ) =
      (Finset.range (2 * L + 1)).image (fun i : ℕ => -(L : ℤ) + (i : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(z + L).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have hre : ∀ f : ℤ → ℕ, ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f z =
      ∑ i ∈ Finset.range (2 * L + 1), f (-(L : ℤ) + (i : ℤ)) := by
    intro f
    rw [himg, Finset.sum_image]
    intro a _ b _ h
    simpa using h
  rw [hre] at hsum ⊢
  have hV := V_dvd m
  obtain ⟨v, hv⟩ := hV
  have hV1 : (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 = v + (4 * (m + 1) ^ 2 + 2) := by
    rw [V_id, hv]
    omega
  have hV0 : (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 = v := by
    rw [hv]
    omega
  rw [hV1]
  rw [hV0] at hsum
  have hnsum : ∑ i ∈ Finset.range (2 * L + 1), n (-(L : ℤ) + (i : ℤ)) =
      ∑ i ∈ Finset.range (2 * L + 1), s (-(L : ℤ) + (i : ℤ)) +
      ∑ i ∈ Finset.range (2 * L + 1), (n (-(L : ℤ) + (i : ℤ)) - s (-(L : ℤ) + (i : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := hns (-(L : ℤ) + (i : ℤ))
    omega
  have key := nat_version m (2 * L) (fun i : ℕ => s (-(L : ℤ) + (i : ℤ)))
    (fun i : ℕ => n (-(L : ℤ) + (i : ℤ)) - s (-(L : ℤ) + (i : ℤ)))
    (by
      by_contra h
      have := hsupp _ h
      simp at this)
    (by
      by_contra h
      have := hsupp _ h
      push_cast at this
      omega)
    (by
      intro i
      have h1 := hup (-(L : ℤ) + (i : ℤ))
      have h2 := hns (-(L : ℤ) + (i : ℤ))
      have e : -(L : ℤ) + ((i + 1 : ℕ) : ℤ) = -(L : ℤ) + (i : ℤ) + 1 := by push_cast; ring
      simp only [e]
      omega)
    (by
      intro i
      have h1 := hdn (-(L : ℤ) + ((i + 1 : ℕ) : ℤ))
      have h2 := hns (-(L : ℤ) + ((i + 1 : ℕ) : ℤ))
      have e : -(L : ℤ) + ((i + 1 : ℕ) : ℤ) - 1 = -(L : ℤ) + (i : ℤ) := by push_cast; ring
      rw [e] at h1
      omega)
    (by
      intro i
      rcases Nat.eq_zero_or_pos (s (-(L : ℤ) + (i : ℤ))) with h | h
      · exact Or.inl h
      · obtain ⟨b, hb4, hb8, hbn⟩ := hrow _ h
        refine Or.inr ⟨by omega, ?_⟩
        exact cost_mono _ b _ hb4 (by omega) hb8)
    (by
      rw [hsum, hv])
  omega

end OMA.A346958H2

namespace OMA.A346958Main

open OMA.S_oeis_a346958

/-- The vertex isoperimetric inequality of `Z^2`: a nonempty finite set `T` with `b` outside
cells adjacent to it satisfies `b >= 4` and `8 |T| + 4 b <= b^2 + 8`. -/
def H1 : Prop :=
  ∀ T : Finset (ℤ × ℤ), T.Nonempty →
    4 ≤ ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}).ncard ∧
    8 * T.card + 4 * ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}).ncard ≤
      ({q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}).ncard ^ 2 + 8

/-- The sequence inequality: `s z` cells in slice `z`, `n z` cells of the closed neighbourhood in
slice `z`; the constraints are those produced by slicing and by `H1`. -/
def H2 : Prop :=
  ∀ (m L : ℕ) (s n : ℤ → ℕ),
    (∀ z : ℤ, s z ≠ 0 → -(L : ℤ) < z ∧ z < (L : ℤ)) →
    (∀ z : ℤ, s (z - 1) ≤ n z) →
    (∀ z : ℤ, s (z + 1) ≤ n z) →
    (∀ z : ℤ, 0 < s z → ∃ b : ℕ, 4 ≤ b ∧ 8 * s z + 4 * b ≤ b ^ 2 + 8 ∧ s z + b ≤ n z) →
    ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), s z = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 →
    (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 ≤
      ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), n z

-- Arithmetic of `V m`.
theorem V_id (m : ℕ) : (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) =
    (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) + 3 * (4 * (m + 1) ^ 2 + 2) := by ring

theorem V_dvd (m : ℕ) : 3 ∣ (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h := V_id k
    have e : (2 * (k + 1) + 1) * (2 * (k + 1) ^ 2 + 2 * (k + 1) + 3) =
        (2 * k + 1) * (2 * k ^ 2 + 2 * k + 3) + 3 * (4 * (k + 1) ^ 2 + 2) := by ring
    rw [e]
    exact Dvd.dvd.add ih (Dvd.intro _ rfl)

theorem V_succ (m : ℕ) : (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 =
    (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 + (4 * (m + 1) ^ 2 + 2) := by
  rw [V_id]
  obtain ⟨c, hc⟩ := V_dvd m
  rw [hc]
  omega

/-- sum over a symmetric integer interval of a function of the absolute value -/
theorem sum_sym (m : ℕ) (G : ℕ → ℕ) :
    ∑ x ∈ Finset.Icc (-(m : ℤ)) m, G x.natAbs = G 0 + 2 * ∑ j ∈ Finset.range m, G (j + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have e : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ)) (insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) k)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · have h1 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      have h2 : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      rw [h1, h2]; ring
    · simp only [Finset.mem_Icc]; push_cast; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

theorem beta_sum (m : ℕ) : ∑ i ∈ Finset.range m, (2 * i + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem V_sum (m : ℕ) : 3 * ((2 * m ^ 2 + 2 * m + 1) + 2 * ∑ i ∈ Finset.range m, (2 * i ^ 2 + 2 * i + 1)) =
    (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 3 * (2 * (k + 1) ^ 2 + 2 * (k + 1) + 1 + 2 * (∑ x ∈ Finset.range k, (2 * x ^ 2 + 2 * x + 1) + (2 * k ^ 2 + 2 * k + 1)))
      = 3 * ((2 * k ^ 2 + 2 * k + 1) + 2 * ∑ i ∈ Finset.range k, (2 * i ^ 2 + 2 * i + 1)) + 3 * (4 * (k+1)^2 + 2) := by ring
    rw [this, ih]; ring

theorem ball2_card (r : ℕ) (B : Finset (ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2| ≤ (r : ℤ)) : B.card = 2 * r ^ 2 + 2 * r + 1 := by
  have hmaps : Set.MapsTo (fun p : ℤ × ℤ => p.1) (↑B) (↑(Finset.Icc (-(r : ℤ)) r)) := by
    intro p hp
    have h := (hB p).1 hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    simp only [← Int.natCast_natAbs] at h
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ x ∈ Finset.Icc (-(r : ℤ)) r,
      (B.filter (fun p : ℤ × ℤ => p.1 = x)).card = 2 * (r - x.natAbs) + 1 := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2) (↑(B.filter (fun p : ℤ × ℤ => p.1 = x))) := by
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    rw [← Finset.card_image_of_injOn hinj]
    have himg : (B.filter (fun p : ℤ × ℤ => p.1 = x)).image (fun p : ℤ × ℤ => p.2) =
        Finset.Icc (-((r - x.natAbs : ℕ) : ℤ)) ((r - x.natAbs : ℕ) : ℤ) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
        have h := (hB p).1 hp
        simp only [← Int.natCast_natAbs] at h
        omega
      · intro hy
        refine ⟨(x, y), ⟨(hB (x, y)).2 ?_, rfl⟩, rfl⟩
        simp only [← Int.natCast_natAbs]
        omega
    rw [himg, Int.card_Icc]
    omega
  rw [Finset.sum_congr rfl hfib, sum_sym r (fun j => 2 * (r - j) + 1)]
  have hrefl : ∑ j ∈ Finset.range r, (2 * (r - (j + 1)) + 1) = ∑ j ∈ Finset.range r, (2 * j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => 2 * j + 1) r]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have : r - (j + 1) = r - 1 - j := by omega
    rw [this]
  rw [hrefl, beta_sum]
  simp only [Nat.sub_zero]
  ring

theorem ball3_card (m : ℕ) (B : Finset (ℤ × ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ)) :
    B.card = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 := by
  have hmaps : Set.MapsTo (fun p : ℤ × ℤ × ℤ => p.1) (↑B) (↑(Finset.Icc (-(m : ℤ)) m)) := by
    intro p hp
    have h := (hB p).1 hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    simp only [← Int.natCast_natAbs] at h
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ x ∈ Finset.Icc (-(m : ℤ)) m,
      (B.filter (fun p : ℤ × ℤ × ℤ => p.1 = x)).card =
        2 * (m - x.natAbs) ^ 2 + 2 * (m - x.natAbs) + 1 := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    have hinj : Set.InjOn (fun p : ℤ × ℤ × ℤ => p.2) (↑(B.filter (fun p : ℤ × ℤ × ℤ => p.1 = x))) := by
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    rw [← Finset.card_image_of_injOn hinj]
    apply ball2_card
    intro q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
      have h := (hB p).1 hp
      simp only [← Int.natCast_natAbs] at h ⊢
      omega
    · intro hq
      refine ⟨(x, q), ⟨(hB (x, q)).2 ?_, rfl⟩, rfl⟩
      simp only [← Int.natCast_natAbs] at hq ⊢
      omega
  rw [Finset.sum_congr rfl hfib, sum_sym m (fun j => 2 * (m - j) ^ 2 + 2 * (m - j) + 1)]
  have hrefl : ∑ j ∈ Finset.range m, (2 * (m - (j + 1)) ^ 2 + 2 * (m - (j + 1)) + 1) =
      ∑ j ∈ Finset.range m, (2 * j ^ 2 + 2 * j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => 2 * j ^ 2 + 2 * j + 1) m]
    apply Finset.sum_congr rfl
    intro j hj
    have : m - (j + 1) = m - 1 - j := by omega
    rw [this]
  rw [hrefl]
  simp only [Nat.sub_zero]
  have h := V_sum m
  omega

theorem step_coord (x : ℤ) (hx : x ≠ 0) : ∃ x' : ℤ, x'.natAbs + 1 = x.natAbs ∧ |x - x'| = 1 ∧ |x' - x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨x + 1, by omega, ?_, ?_⟩ <;> simp
  · refine ⟨x - 1, by omega, ?_, ?_⟩ <;> simp

theorem ball_conn (m : ℕ) (B : Finset (ℤ × ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ)) :
    ∀ k : ℕ, ∀ p : ℤ × ℤ × ℤ, p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs = k → p ∈ B →
      Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Adj x y) p (0, 0, 0) ∧
      Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Adj x y) (0, 0, 0) p := by
  intro k
  induction k with
  | zero =>
    rintro ⟨x, y, z⟩ hk hp
    simp only at hk
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hz : z = 0 := by omega
    subst hx hy hz
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    rintro ⟨x, y, z⟩ hk hp
    simp only at hk
    have hpm := (hB (x, y, z)).1 hp
    simp only [← Int.natCast_natAbs] at hpm
    have key : ∀ q : ℤ × ℤ × ℤ, q.1.natAbs + q.2.1.natAbs + q.2.2.natAbs = k →
        Adj (x, y, z) q → Adj q (x, y, z) →
        Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Adj x y) (x, y, z) (0, 0, 0) ∧
        Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Adj x y) (0, 0, 0) (x, y, z) := by
      intro q hq h1 h2
      have hqB : q ∈ B := by
        rw [hB]
        simp only [← Int.natCast_natAbs]
        omega
      obtain ⟨i1, i2⟩ := ih q hq hqB
      exact ⟨Relation.ReflTransGen.head ⟨hp, hqB, h1⟩ i1, Relation.ReflTransGen.tail i2 ⟨hqB, hp, h2⟩⟩
    by_cases hx : x ≠ 0
    · obtain ⟨x', h1, h2, h3⟩ := step_coord x hx
      exact key (x', y, z) (by simp only; omega) (by simp [Adj, h2]) (by simp [Adj, h3])
    · by_cases hy : y ≠ 0
      · obtain ⟨y', h1, h2, h3⟩ := step_coord y hy
        exact key (x, y', z) (by simp only; omega) (by simp [Adj, h2]) (by simp [Adj, h3])
      · have hz : z ≠ 0 := by
          intro hz
          rw [not_not] at hx hy
          subst hx hy hz
          simp at hk
        obtain ⟨z', h1, h2, h3⟩ := step_coord z hz
        exact key (x, y, z') (by simp only; omega) (by simp [Adj, h2]) (by simp [Adj, h3])

theorem ball_poly (m : ℕ) (B : Finset (ℤ × ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ)) : IsPolycube B := by
  intro p hp q hq
  exact Relation.ReflTransGen.trans (ball_conn m B hB _ p rfl hp).1 (ball_conn m B hB _ q rfl hq).2

theorem ball_exists (m : ℕ) : ∃ B : Finset (ℤ × ℤ × ℤ),
    ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ) := by
  refine ⟨((Finset.Icc (-(m : ℤ)) m) ×ˢ ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m))).filter
    (fun p => |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ)), ?_⟩
  intro p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  simp only [← Int.natCast_natAbs] at h
  omega

/-- the boundary of the ball of radius m lies in the ball of radius m+1 minus the ball of radius m -/
theorem ball_bd (m : ℕ) (B B' : Finset (ℤ × ℤ × ℤ))
    (hB : ∀ p : ℤ × ℤ × ℤ, p ∈ B ↔ |p.1| + |p.2.1| + |p.2.2| ≤ (m : ℤ))
    (hB' : ∀ p : ℤ × ℤ × ℤ, p ∈ B' ↔ |p.1| + |p.2.1| + |p.2.2| ≤ ((m + 1 : ℕ) : ℤ)) :
    boundarySize B ≤ B'.card - B.card := by
  have hsub : B ⊆ B' := by
    intro p hp
    have h := (hB p).1 hp
    rw [hB']
    push_cast
    omega
  have hset : {q : ℤ × ℤ × ℤ | q ∉ B ∧ ∃ p ∈ B, Adj p q} ⊆ ↑(B' \ B) := by
    rintro q ⟨hq, p, hp, hadj⟩
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
    refine ⟨?_, hq⟩
    have h := (hB p).1 hp
    rw [hB']
    unfold Adj at hadj
    push_cast
    simp only [← Int.natCast_natAbs] at h hadj ⊢
    omega
  unfold boundarySize
  calc ({q : ℤ × ℤ × ℤ | q ∉ B ∧ ∃ p ∈ B, Adj p q}).ncard ≤ (↑(B' \ B) : Set (ℤ × ℤ × ℤ)).ncard :=
        Set.ncard_le_ncard hset (Finset.finite_toSet _)
    _ = (B' \ B).card := Set.ncard_coe_finset _
    _ = B'.card - B.card := Finset.card_sdiff_of_subset hsub

theorem lower (hH1 : H1) (hH2 : H2) (m : ℕ) (S : Finset (ℤ × ℤ × ℤ))
    (hS : S.card = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3) :
    4 * (m + 1) ^ 2 + 2 ≤ boundarySize S := by
  classical
  set K : ℕ := ∑ p ∈ S, (p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs) with hK
  have hKp : ∀ p ∈ S, p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs ≤ K := fun p hp =>
    Finset.single_le_sum (f := fun p : ℤ × ℤ × ℤ => p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs)
      (fun _ _ => Nat.zero_le _) hp
  set Bd : Set (ℤ × ℤ × ℤ) := {q | q ∉ S ∧ ∃ p ∈ S, Adj p q} with hBd
  have hBdK : ∀ q ∈ Bd, q.1.natAbs + q.2.1.natAbs + q.2.2.natAbs ≤ K + 1 := by
    rintro q ⟨_, p, hp, hadj⟩
    have := hKp p hp
    unfold Adj at hadj
    simp only [← Int.natCast_natAbs] at hadj
    omega
  have hfin : Bd.Finite := by
    apply Set.Finite.subset (Finset.finite_toSet
      ((Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ)) ×ˢ
        ((Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ)) ×ˢ
          (Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ)))))
    intro q hq
    have := hBdK q hq
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  set N : Finset (ℤ × ℤ × ℤ) := S ∪ hfin.toFinset with hN
  have hNmem : ∀ q, q ∈ N ↔ q ∈ S ∨ q ∈ Bd := by
    intro q
    rw [hN, Finset.mem_union, Set.Finite.mem_toFinset]
  have hdisj : Disjoint S hfin.toFinset := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Set.Finite.mem_toFinset] at hp'
    exact hp'.1 hp
  have hNcard : N.card = S.card + boundarySize S := by
    rw [hN, Finset.card_union_of_disjoint hdisj]
    congr 1
    unfold boundarySize
    exact (Set.ncard_eq_toFinset_card Bd hfin).symm
  set L : ℕ := K + 2 with hL
  set s : ℤ → ℕ := fun z => (S.filter (fun p => p.2.2 = z)).card with hs
  set n : ℤ → ℕ := fun z => (N.filter (fun p => p.2.2 = z)).card with hn
  have h1 : ∀ z : ℤ, s z ≠ 0 → -(L : ℤ) < z ∧ z < (L : ℤ) := by
    intro z hz
    obtain ⟨p, hp⟩ := Finset.card_ne_zero.mp hz
    rw [Finset.mem_filter] at hp
    have h := hKp p hp.1
    have h' := hp.2
    omega
  have h2 : ∀ z : ℤ, s (z - 1) ≤ n z := by
    intro z
    apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1, p.2.2 + 1))
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe, Finset.mem_filter, hNmem]
      refine ⟨?_, by simp only; omega⟩
      by_cases hq : (p.1, p.2.1, p.2.2 + 1) ∈ S
      · exact Or.inl hq
      · exact Or.inr ⟨hq, p, hp.1, by simp [Adj]⟩
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (Prod.ext hpq.2.1 (by omega))
  have h3 : ∀ z : ℤ, s (z + 1) ≤ n z := by
    intro z
    apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1, p.2.2 - 1))
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe, Finset.mem_filter, hNmem]
      refine ⟨?_, by simp only; omega⟩
      by_cases hq : (p.1, p.2.1, p.2.2 - 1) ∈ S
      · exact Or.inl hq
      · exact Or.inr ⟨hq, p, hp.1, by simp [Adj]⟩
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (Prod.ext hpq.2.1 (by omega))
  have h4 : ∀ z : ℤ, 0 < s z →
      ∃ b : ℕ, 4 ≤ b ∧ 8 * s z + 4 * b ≤ b ^ 2 + 8 ∧ s z + b ≤ n z := by
    intro z hz
    set T : Finset (ℤ × ℤ) := (S.filter (fun p => p.2.2 = z)).image (fun p => (p.1, p.2.1)) with hT
    have hTmem : ∀ t : ℤ × ℤ, t ∈ T ↔ (t.1, t.2, z) ∈ S := by
      intro t
      rw [hT, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, y, w⟩, hp, rfl⟩
        rw [Finset.mem_filter] at hp
        have hw : w = z := hp.2
        subst hw
        exact hp.1
      · intro h
        exact ⟨(t.1, t.2, z), by rw [Finset.mem_filter]; exact ⟨h, rfl⟩, rfl⟩
    have hTcard : T.card = s z := by
      rw [hT]
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (Prod.ext hpq.2 (hp.2.trans hq.2.symm))
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos, hTcard]
      exact hz
    obtain ⟨hb4, hbineq⟩ := hH1 T hTne
    set Bd2 : Set (ℤ × ℤ) := {q | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1} with hBd2
    have hfin2 : Bd2.Finite := Set.finite_of_ncard_pos (by omega)
    refine ⟨Bd2.ncard, hb4, by rw [← hTcard]; exact hbineq, ?_⟩
    have hsubN : (S.filter (fun p => p.2.2 = z)) ∪
        hfin2.toFinset.image (fun q : ℤ × ℤ => (q.1, q.2, z)) ⊆ N.filter (fun p => p.2.2 = z) := by
      intro p hp
      rw [Finset.mem_union] at hp
      rw [Finset.mem_filter, hNmem]
      rcases hp with hp | hp
      · rw [Finset.mem_filter] at hp
        exact ⟨Or.inl hp.1, hp.2⟩
      · rw [Finset.mem_image] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [Set.Finite.mem_toFinset] at hq
        obtain ⟨hqT, t, ht, hadj⟩ := hq
        refine ⟨Or.inr ⟨?_, (t.1, t.2, z), (hTmem t).1 ht, ?_⟩, rfl⟩
        · intro h
          exact hqT ((hTmem q).2 h)
        · simpa [Adj] using hadj
    have hdisj2 : Disjoint (S.filter (fun p => p.2.2 = z))
        (hfin2.toFinset.image (fun q : ℤ × ℤ => (q.1, q.2, z))) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_image] at hp'
      obtain ⟨q, hq, rfl⟩ := hp'
      rw [Set.Finite.mem_toFinset] at hq
      rw [Finset.mem_filter] at hp
      exact hq.1 ((hTmem q).2 hp.1)
    have hcard2 : (hfin2.toFinset.image (fun q : ℤ × ℤ => (q.1, q.2, z))).card = Bd2.ncard := by
      rw [Finset.card_image_of_injective]
      · exact (Set.ncard_eq_toFinset_card Bd2 hfin2).symm
      · intro a b h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.1
    calc s z + Bd2.ncard = ((S.filter (fun p => p.2.2 = z)) ∪
          hfin2.toFinset.image (fun q : ℤ × ℤ => (q.1, q.2, z))).card := by
          rw [Finset.card_union_of_disjoint hdisj2, hcard2]
      _ ≤ n z := Finset.card_le_card hsubN
  have hsum_s : ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), s z = S.card := by
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    have := hKp p hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  have hsum_n : ∑ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), n z = N.card := by
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    rw [Finset.mem_coe, hNmem] at hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    rcases hp with hp | hp
    · have := hKp p hp
      omega
    · have := hBdK p hp
      omega
  have hfinal := hH2 m L s n h1 h2 h3 h4 (by rw [hsum_s, hS])
  rw [hsum_n, hNcard, hS, V_succ] at hfinal
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346958.main := by
  intro hH1 hH2 m
  obtain ⟨B, hB⟩ := ball_exists m
  obtain ⟨B', hB'⟩ := ball_exists (m + 1)
  have hcard := ball3_card m B hB
  have hcard' := ball3_card (m + 1) B' hB'
  have hbd := ball_bd m B B' hB hB'
  have hpoly := ball_poly m B hB
  have hupper : boundarySize B ≤ 4 * (m + 1) ^ 2 + 2 := by
    rw [hcard, hcard'] at hbd
    have e : (2 * (m + 1) + 1) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 =
        (2 * m + 3) * (2 * (m + 1) ^ 2 + 2 * (m + 1) + 3) / 3 := by
      have : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      rw [this]
    rw [e, V_succ] at hbd
    omega
  have hlowerB := lower hH1 hH2 m B hcard
  have hmem : (4 * (m + 1) ^ 2 + 2) ∈ {k : ℕ | ∃ S : Finset (ℤ × ℤ × ℤ),
      S.card = (2 * m + 1) * (2 * m ^ 2 + 2 * m + 3) / 3 ∧ IsPolycube S ∧ boundarySize S = k} :=
    ⟨B, hcard, hpoly, le_antisymm hupper hlowerB⟩
  unfold a
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · obtain ⟨S, hS, _, hk⟩ := Nat.sInf_mem ⟨_, hmem⟩
    rw [← hk]
    exact lower hH1 hH2 m S hS

end OMA.A346958Main

theorem OMA.solution : type_of% @OMA.S_oeis_a346958.main := by
  exact OMA.A346958Main.main OMA.A346958H1.H1_proof OMA.A346958H2.H2_proof
