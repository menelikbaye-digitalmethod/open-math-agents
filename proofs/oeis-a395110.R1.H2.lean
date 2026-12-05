import OMAReductions.R_oeis_a395110_R1
import Mathlib

/-!
Summation by parts equates the mixed difference energy with the sum of products
of the axial curvatures. Selecting one curvature per cell according to its
distances from the sides gives a telescoping upper bound on this energy.
Equality pins the central rows and columns. The transverse zero - energy identity
from `oeis - a395110.R1` then recovers successive rows from the central trace.
-/

namespace OMA.GridTrace

open Finset

private abbrev Plane := ℕ → ℕ → ℤ

private def ax (f : Plane) (x y : ℕ) : ℤ :=
  2 * f x y - f (x - 1) y - f (x + 1) y

private def ay (f : Plane) (x y : ℕ) : ℤ :=
  2 * f x y - f x (y - 1) - f x (y + 1)

private def mix (f : Plane) (x y : ℕ) : ℤ :=
  f (x + 1) (y + 1) - f x (y + 1) - f (x + 1) y + f x y

private def border (n : ℕ) (f : Plane) : Prop :=
  ∀ x y, x ≤ n + 1 → y ≤ n + 1 → x = 0 ∨ x = n + 1 ∨ y = 0 ∨ y = n + 1 → f x y = 0

private def binary (n : ℕ) (f : Plane) : Prop :=
  ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
    (0 ≤ ax f x y ∧ ax f x y ≤ 1) ∧ (0 ≤ ay f x y ∧ ay f x y ≤ 1)

private def dep (n x : ℕ) := min x (n + 1 - x)
private def mid (n : ℕ) := (n + 1) / 2
private def opp (n : ℕ) := n + 1 - mid n

private def wedge (n : ℕ) (f : Plane) : ℤ :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    if dep n (i + 1) ≤ dep n (j + 1) then ay f (i + 1) (j + 1) else ax f (i + 1) (j + 1)

private def corners (n : ℕ) (f : Plane) : ℤ :=
  f (mid n) (mid n) + f (mid n) (opp n) + f (opp n) (mid n) + f (opp n) (opp n)

private def defect (n : ℕ) (f : Plane) : ℤ :=
  if mid n = opp n then ay f (mid n) (mid n) else 0

private theorem sum_bends (a r : ℕ) (g : ℕ → ℤ) :
    (∑ i ∈ range r, (2*g (a + i + 1) - g (a + i) - g (a + i + 2))) = 
    g (a + 1) - g a + g (a + r) - g (a + r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    simp only [← Nat.add_assoc]
    ring

private theorem sum_ends (r : ℕ) (g : ℕ → ℤ) :
    (∑ i ∈ range (r + 2), g i) = 
      g 0 + (∑ i ∈ range r, g (i + 1)) + g (r + 1) := by
  rw [sum_range_succ, sum_range_succ']
  ac_rfl

/-- The selected curvatures on each outer layer telescope to the boundary
terms for the inside square. An odd side length leaves one central curvature. -/
private theorem wedge_eval (n : ℕ) (hn : 1 ≤ n) (f : Plane) :
    wedge n f = corners n f - defect n f -
      (f 1 0 + f n 0 + f 1 (n + 1) + f n (n + 1)) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases n with _|_|_|r
    · omega
    · norm_num [wedge, corners, defect, dep, mid, opp, ay, sum_range_succ]
      ring
    · norm_num [wedge, corners, defect, dep, mid, opp, ay, sum_range_succ]
      ring
    let s := r + 1
    let g : Plane := fun x y => f (x + 1) (y + 1)
    change wedge (s + 2) f = _
    have left (a : ℕ) (ha : a = 1 ∨ a = s + 2) :
        (∑ j ∈ range (s + 2),
          (if dep (s + 2) a ≤ dep (s + 2) (j + 1) then ay f a (j + 1) else ax f a (j + 1))) = 
        f a 1 - f a 0 + f a (s + 2) - f a (s + 3) := by
      convert sum_bends 0 (s + 2) (f a) using 1
      · apply sum_congr rfl
        intro j hj
        have h := mem_range.mp hj
        have hdep : dep (s + 2) a ≤ dep (s + 2) (j + 1) := by unfold dep; omega
        rw [if_pos hdep]
        simp [ay]
      · simp
    have right (b : ℕ) (hb : b = 1 ∨ b = s + 2) :
        (∑ i ∈ range s,
          (if dep (s + 2) (i + 2) ≤ dep (s + 2) b then ay f (i + 2) b else ax f (i + 2) b)) = 
        f 2 b - f 1 b + f (s + 1) b - f (s + 2) b := by
      convert sum_bends 1 s (fun x => f x b) using 1
      · apply sum_congr rfl
        intro i hi
        have h := mem_range.mp hi
        have hdep : ¬ dep (s + 2) (i + 2) ≤ dep (s + 2) b := by unfold dep; omega
        rw [if_neg hdep]
        simp [ax, Nat.add_comm 1 i, Nat.add_assoc]
      · simp [Nat.add_comm 1 s, Nat.add_assoc]
    have inner (i j : ℕ) (hi : i < s) (hj : j < s) :
        (if dep (s + 2) (i + 2) ≤ dep (s + 2) (j + 2) then ay f (i + 2) (j + 2)
          else ax f (i + 2) (j + 2)) = 
        if dep s (i + 1) ≤ dep s (j + 1) then ay g (i + 1) (j + 1)
          else ax g (i + 1) (j + 1) := by
      have di : dep (s + 2) (i + 2) = dep s (i + 1) + 1 := by unfold dep; omega
      have dj : dep (s + 2) (j + 2) = dep s (j + 1) + 1 := by unfold dep; omega
      simp [di, dj, ay, ax, g]
    have split :
        wedge (s + 2) f = 
          (f 1 1 - f 1 0 + f 1 (s + 2) - f 1 (s + 3)) + (f (s + 2) 1 - f (s + 2) 0 + f (s + 2) (s + 2) - f (s + 2) (s + 3)) + (f 2 1 - f 1 1 + f (s + 1) 1 - f (s + 2) 1) + (f 2 (s + 2) - f 1 (s + 2) + f (s + 1) (s + 2) - f (s + 2) (s + 2)) + wedge s g := by
      unfold wedge
      rw [sum_ends, left 1 (Or.inl rfl), left (s + 2) (Or.inr rfl)]
      conv_lhs =>
        congr
        · congr
          · skip
          · arg 2
            intro i
            rw [sum_ends]
        · skip
      rw [sum_add_distrib, sum_add_distrib, right 1 (Or.inl rfl), right (s + 2) (Or.inr rfl)]
      have eq : (∑ i ∈ range s, ∑ j ∈ range s,
          if dep (s + 2) (i + 2) ≤ dep (s + 2) (j + 2) then ay f (i + 2) (j + 2)
          else ax f (i + 2) (j + 2)) = 
          ∑ i ∈ range s, ∑ j ∈ range s, if dep s (i + 1) ≤ dep s (j + 1) then
            ay g (i + 1) (j + 1) else ax g (i + 1) (j + 1) :=
        sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => inner i j (mem_range.mp hi) (mem_range.mp hj)))
      rw [eq]
      ring
    have hm : mid (s + 2) = mid s + 1 := by unfold mid; omega
    have ho : opp (s + 2) = opp s + 1 := by unfold opp mid; omega
    have hc : corners (s + 2) f = corners s g := by simp [corners, hm, ho, g]
    have hd : defect (s + 2) f = defect s g := by
      unfold defect
      rw [hm, ho]
      simp only [Nat.add_left_inj]
      split
      · simp [ay, g, show mid s + 1 - 1 = mid s by omega,
          show mid s - 1 + 1 = mid s by unfold mid; omega]
      · rfl
    rw [split, ih s (by omega) (by omega) g]
    change _ = corners (s + 2) f - defect (s + 2) f - _
    rw [hc, hd]
    dsimp [g]
    ring

/-- Two applications of summation by parts move one difference in each
direction from one factor of the mixed energy to the other. -/
private theorem energy (n : ℕ) (f : Plane) (bd : border n f) :
    (∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), mix f x y ^ 2) = 
      ∑ x ∈ range n, ∑ y ∈ range n, ax f (x + 1) (y + 1) * ay f (x + 1) (y + 1) := by
  let d := fun x y => f x (y + 1) - f x y
  have line (y : ℕ) (hy : y < n + 1) :
      (∑ x ∈ range (n + 1), mix f x y ^ 2) = 
      ∑ x ∈ range n, (ax f (x + 1) (y + 1) - ax f (x + 1) y) * d (x + 1) y := by
    have h := OMA.GridEnergy.parts n (fun x => d x y) (fun x => d x y)
    have b0 : d 0 y = 0 := by
      simp [d, bd 0 y (by omega) (by omega) (by tauto),
        bd 0 (y + 1) (by omega) (by omega) (by tauto)]
    have bN : d (n + 1) y = 0 := by
      simp [d, bd (n + 1) y le_rfl (by omega) (by tauto),
        bd (n + 1) (y + 1) le_rfl (by omega) (by tauto)]
    simp only [b0, bN, mul_zero, add_zero, sub_zero] at h
    convert h using 1 <;> apply sum_congr rfl <;> intro i hi <;>
      simp only [mix, ax, d, Nat.add_sub_cancel] <;> ring
  rw [sum_comm]
  calc
    _ = ∑ y ∈ range (n + 1), ∑ x ∈ range n,
          (ax f (x + 1) (y + 1) - ax f (x + 1) y) * d (x + 1) y :=
      sum_congr rfl (fun y hy => line y (mem_range.mp hy))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      have hx' := mem_range.mp hx
      have b (y : ℕ) (hy : y = 0 ∨ y = n + 1) : ax f (x + 1) y = 0 := by
        unfold ax
        rw [bd (x + 1) y (by omega) (by omega) (by tauto),
          bd (x + 1 - 1) y (by omega) (by omega) (by tauto),
          bd (x + 1 + 1) y (by omega) (by omega) (by tauto)]
        ring
      have h := OMA.GridEnergy.parts n (f (x + 1)) (ax f (x + 1))
      simp only [b 0 (Or.inl rfl), b (n + 1) (Or.inr rfl), mul_zero, add_zero, sub_zero] at h
      simpa only [d, mul_comm, ay, Nat.add_sub_cancel, Nat.reduceAdd] using h

private def sign (n i : ℕ) : ℤ :=
  if i < mid n then 1 else if opp n ≤ i then - 1 else 0

private theorem sign_cases (n i : ℕ) :
    sign n i = 1 ∨ sign n i = 0 ∨ sign n i =  - 1 := by
  unfold sign
  split_ifs <;> simp

private theorem signed_line (n : ℕ) (g : ℕ → ℤ) :
    (∑ i ∈ range (n + 1), sign n i * (g (i + 1) - g i)) = 
    g (mid n) - g 0 + g (opp n) - g (n + 1) := by
  let k := mid n
  let l := opp n
  have hkl : k ≤ l := by dsimp [k,l,mid,opp]; omega
  have hn : l + k = n + 1 := by dsimp [k,l,mid,opp]; omega
  rw [← hn, sum_range_add, ← show k + (l - k) = l by omega, sum_range_add]
  have first : (∑ i ∈ range k, sign n i * (g (i + 1) - g i)) = g k - g 0 := by
    rw [← sum_range_sub g]
    apply sum_congr rfl
    intro i hi
    simp [sign, show i < mid n from mem_range.mp hi]
  have middle : (∑ i ∈ range (l - k), sign n (k + i) * (g (k + i + 1) - g (k + i))) = 0 := by
    apply sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    have h₁ : ¬ k + i < mid n := by change ¬ k + i < k; omega
    have h₂ : ¬ opp n ≤ k + i := by change ¬ l ≤ k + i; omega
    simp [sign, h₁, h₂]
  rw [show k + (l - k) = l by omega, first, middle]
  have last : (∑ i ∈ range k, sign n (l + i) * (g (l + i + 1) - g (l + i))) = 
      g l - g (l + k) := by
    have eq := sum_range_sub (fun i => g (l + i)) k
    simp only [Nat.add_zero] at eq
    rw [← neg_sub, ← eq, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have h₁ : ¬ l + i < mid n := by change ¬ l + i < k; omega
    have h₂ : opp n ≤ l + i := by change l ≤ l + i; omega
    simp [sign, h₁, h₂, Nat.add_assoc]
  rw [last]
  ring

private theorem signed_mix (n : ℕ) (f : Plane) (bd : border n f) :
    (∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1),
        sign n x * sign n y * mix f x y) = corners n f := by
  have line (x : ℕ) (hx : x < n + 1) :
      (∑ y ∈ range (n + 1), sign n x * sign n y * mix f x y) = 
      sign n x * ((f (x + 1) (mid n) - f x (mid n)) + (f (x + 1) (opp n) - f x (opp n))) := by
    have p := signed_line n (fun y => f (x + 1) y - f x y)
    have b (a y : ℕ) (ha : a ≤ n + 1) (hy : y = 0 ∨ y = n + 1) : f a y = 0 :=
      bd a y ha (by omega) (by tauto)
    rw [b (x + 1) 0 (by omega) (by tauto), b x 0 (by omega) (by tauto),
      b (x + 1) (n + 1) (by omega) (by tauto), b x (n + 1) (by omega) (by tauto)] at p
    have eq (y : ℕ) : (f (x + 1) (y + 1) - f x (y + 1)) -
        (f (x + 1) y - f x y) = mix f x y := by unfold mix; ring
    simp only [eq, sub_self, sub_zero] at p
    simp_rw [mul_assoc, ← mul_sum, p]
  rw [sum_congr rfl (fun x hx => line x (mem_range.mp hx))]
  simp_rw [mul_add, sum_add_distrib]
  rw [signed_line n (fun x => f x (mid n)), signed_line n (fun x => f x (opp n))]
  unfold corners
  have ml : mid n ≤ n + 1 := by unfold mid; omega
  have ol : opp n ≤ n + 1 := Nat.sub_le .. 
  rw [bd 0 (mid n) (by omega) ml (by tauto), bd 0 (opp n) (by omega) ol (by tauto),
    bd (n + 1) (mid n) le_rfl ml (by tauto), bd (n + 1) (opp n) le_rfl ol (by tauto)]
  ring

private theorem grid_sum_nonneg {r : ℕ} {a : ℕ → ℕ → ℤ}
    (h : ∀ i j, i < r → j < r → 0 ≤ a i j) :
    0 ≤ ∑ i ∈ range r, ∑ j ∈ range r, a i j :=
  sum_nonneg fun i hi => sum_nonneg fun j hj => h i j (mem_range.mp hi) (mem_range.mp hj)

private theorem grid_sum_zero {r : ℕ} {a : ℕ → ℕ → ℤ}
    (h : ∀ i j, i < r → j < r → 0 ≤ a i j)
    (hz : (∑ i ∈ range r, ∑ j ∈ range r, a i j) = 0)
    (i j : ℕ) (hi : i < r) (hj : j < r) : a i j = 0 := by
  have row := (sum_eq_zero_iff_of_nonneg
    (fun i hi => sum_nonneg (fun j hj => h i j (mem_range.mp hi) (mem_range.mp hj)))).mp hz
  exact (sum_eq_zero_iff_of_nonneg (fun j hj => h i j hi (mem_range.mp hj))).mp
    (row i (mem_range.mpr hi)) j (mem_range.mpr hj)

private theorem int_square_bound (a b : ℤ)
    (hb : b = 1 ∨ b = 0 ∨ b =  - 1) : 0 ≤ a^2 - b*a := by
  rcases hb with rfl | rfl | rfl
  · have h : 0 ≤ a*(a - 1) := by
      by_cases ha : a ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos ha (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith
  · simpa using sq_nonneg a
  · have h : 0 ≤ a*(a + 1) := by
      by_cases ha : 0 ≤ a
      · exact mul_nonneg ha (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    linarith

/-- The selected axial curvatures telescope to the central values, and the mixed
difference energy lies between this sum and the signed mixed difference sum. -/
private theorem shape (n : ℕ) (hn : 2 ≤ n) (f : Plane)
    (bd : border n f) (bits : binary n f) :
    (∀ i j, i ≤ n → j ≤ n →
      mix f i j = 0 ∨ mix f i j = sign n i * sign n j) ∧
    (∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
      dep n x ≤ dep n y → ay f x y ≤ ax f x y) ∧
    (mid n = opp n → ay f (mid n) (mid n) = 0) := by
  let a := fun i j => mix f i j ^ 2 - sign n i * sign n j * mix f i j
  let b := fun i j =>
    (if dep n (i + 1) ≤ dep n (j + 1) then ay f (i + 1) (j + 1) else ax f (i + 1) (j + 1)) -
      ax f (i + 1) (j + 1) * ay f (i + 1) (j + 1)
  have ha (i j : ℕ) (_ : i < n + 1) (_ : j < n + 1) : 0 ≤ a i j := by
    apply int_square_bound
    rcases sign_cases n i with h | h | h <;> rcases sign_cases n j with h' | h' | h' <;>
      simp [h, h']
  have hb (i j : ℕ) (hi : i < n) (hj : j < n) : 0 ≤ b i j := by
    obtain ⟨⟨a₀,a₁⟩,⟨b₀,b₁⟩⟩ := bits (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
    dsimp [b]
    split <;> nlinarith [mul_nonneg (sub_nonneg.mpr a₁) b₀,
      mul_nonneg (sub_nonneg.mpr b₁) a₀]
  have bd' (x y : ℕ) (hx : x = 1 ∨ x = n) (hy : y = 0 ∨ y = n + 1) : f x y = 0 :=
    bd x y (by omega) (by omega) (by tauto)
  have w := wedge_eval n (by omega) f
  simp only [bd' 1 0 (Or.inl rfl) (Or.inl rfl), bd' n 0 (Or.inr rfl) (Or.inl rfl),
    bd' 1 (n + 1) (Or.inl rfl) (Or.inr rfl), bd' n (n + 1) (Or.inr rfl) (Or.inr rfl),
    add_zero, sub_zero] at w
  have ed : 0 ≤ defect n f := by
    unfold defect
    split
    · exact (bits _ _ (by unfold mid; omega) (by unfold mid; omega)
        (by unfold mid; omega) (by unfold mid; omega)).2.1
    · rfl
  have e₁ : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i j) = 
       (∑ i ∈ range n, ∑ j ∈ range n, ax f (i + 1) (j + 1) * ay f (i + 1) (j + 1)) -
         corners n f := by
    simp only [a, sum_sub_distrib, energy n f bd, signed_mix n f bd]
  have e₂ : (∑ i ∈ range n, ∑ j ∈ range n, b i j) = 
       corners n f - defect n f -
         (∑ i ∈ range n, ∑ j ∈ range n, ax f (i + 1) (j + 1) * ay f (i + 1) (j + 1)) := by
    simp only [b, sum_sub_distrib]
    change wedge n f - _ = _
    rw [w]
  have h₁ := grid_sum_nonneg ha
  have h₂ := grid_sum_nonneg hb
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    have e := grid_sum_zero ha (by linarith) i j (by omega) (by omega)
    have e' : mix f i j * (mix f i j - sign n i * sign n j) = 0 := by
      dsimp [a] at e
      linarith
    exact (mul_eq_zero.mp e').imp id sub_eq_zero.mp
  · intro x y hx hxn hy hyn hxy
    have e := grid_sum_zero hb (by linarith) (x - 1) (y - 1) (by omega) (by omega)
    simp only [b, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, if_pos hxy] at e
    have ⟨ha', hb'⟩ := bits x y hx hxn hy hyn
    by_contra! h
    have q : ax f x y = 0 ∧ ay f x y = 1 := by omega
    simp [q.1,q.2] at e
  · intro h
    have z : defect n f = 0 := by linarith
    simpa [defect, h] using z

private def swap (f : Plane) : Plane := fun x y => f y x

private theorem swap_border {n : ℕ} {f : Plane} (bd : border n f) : border n (swap f) :=
  fun x y hx hy e => bd y x hy hx (by tauto)

private theorem swap_binary {n : ℕ} {f : Plane} (h : binary n f) : binary n (swap f) :=
  fun x y hx hxn hy hyn => (h y x hy hyn hx hxn).symm

/-- The middle two rows and columns coincide for an even side length, and
the middle three coincide for an odd side length. -/
private theorem central_flat {n : ℕ} (hn : 2 ≤ n) {f : Plane}
    (bd : border n f) (bits : binary n f) :
    (∀ x, x ≤ n + 1 → f x (n / 2 + 1) = f x (n / 2) ∧
      f x (n + 1 - n / 2) = f x (n / 2)) ∧
    (∀ y, y ≤ n + 1 → f (n / 2 + 1) y = f (n / 2) y ∧
      f (n + 1 - n / 2) y = f (n / 2) y) := by
  have one {g : Plane} (gb : border n g) (gi : binary n g) :
      ∀ x, x ≤ n + 1 → g x (n / 2 + 1) = g x (n / 2) ∧
        g x (n + 1 - n / 2) = g x (n / 2) := by
    obtain ⟨hm, _, hz⟩ := shape n hn g gb gi
    let d := fun y x => g x (y + 1) - g x y
    have ends (y : ℕ) (hy : y ≤ n) : d y 0 = 0 ∧ d y (n + 1) = 0 := by
      simp [d, gb 0 y (by omega) (by omega) (by tauto),
        gb 0 (y + 1) (by omega) (by omega) (by tauto),
        gb (n + 1) y le_rfl (by omega) (by tauto),
        gb (n + 1) (y + 1) le_rfl (by omega) (by tauto)]
    have step (x y : ℕ) : d y (x + 1) - d y x = mix g x y := by unfold d mix; ring
    let m := n / 2
    let k := mid n
    by_cases h : mid n = opp n
    · have hkm : k = m + 1 := by dsimp [k,m,mid,opp] at *; omega
      have hN : n + 1 - m = k + 1 := by dsimp [k,m,mid,opp] at *; omega
      have bounds (y : ℕ) (hy : y = m ∨ y = k) (x : ℕ) (hx : x ≤ n + 1) :
          0 ≤ sign n y * d y x ∧ sign n y * d y x ≤ sign n y * d y k := by
        have hyl : y ≤ n := by dsimp [k,mid] at *; omega
        have hysq : sign n y * sign n y = 1 := by
          unfold sign
          rcases hy with rfl | rfl
          · simp [show m < mid n by omega]
          · simp [show ¬ k < mid n by exact lt_irrefl _, show opp n ≤ k by exact h.ge]
        let c := fun x => sign n y * d y x
        have diff (x : ℕ) (hx : x ≤ n) :
            c (x + 1) - c x = 0 ∨ c (x + 1) - c x = sign n x := by
          rcases hm x y hx hyl with q | q
          · left
            dsimp [c]
            rw [← mul_sub, step, q, mul_zero]
          · right
            dsimp [c]
            rw [← mul_sub, step, q, mul_left_comm, hysq, mul_one]
        have inc (x : ℕ) (hx : x < k) : c x ≤ c (x + 1) := by
          have q := diff x (by dsimp [k,mid] at *; omega)
          have hs : sign n x = 1 := if_pos hx
          omega
        have dec (x : ℕ) (hx : k ≤ x) (hxn : x ≤ n) : c (x + 1) ≤ c x := by
          have q := diff x hxn
          have hs : sign n x =  - 1 := by
            unfold sign
            rw [if_neg (by change ¬ x < k; omega), if_pos (by rw [← h]; exact hx)]
          omega
        have hkN : k ≤ n + 1 := by dsimp [k,mid]; omega
        have ml : Monotone (fun i => c (min i k)) := monotone_nat_of_le_succ (by
          intro i
          by_cases hi : i < k
          · simpa [min_eq_left hi.le, min_eq_left (show i + 1 ≤ k by omega)] using inc i hi
          · simp [min_eq_right (show k ≤ i by omega), min_eq_right (show k ≤ i + 1 by omega)])
        have mr : Monotone (fun i => c (n + 1 - min i (n + 1 - k))) := monotone_nat_of_le_succ (by
          intro i
          by_cases hi : i < n + 1 - k
          · simpa only [min_eq_left hi.le, min_eq_left (show i + 1 ≤ n + 1 - k by omega),
              show n + 1 - (i + 1) + 1 = n + 1 - i by omega] using
                dec (n + 1 - (i + 1)) (by omega) (by omega)
          · simp [min_eq_right (show n + 1 - k ≤ i by omega), min_eq_right (show n + 1 - k ≤ i + 1 by omega)])
        have b0 : c 0 = 0 := by simp [c, (ends y hyl).1]
        have bN : c (n + 1) = 0 := by simp [c, (ends y hyl).2]
        rcases le_total x k with h' | h'
        · exact ⟨by simpa [min_eq_left h', b0] using ml (Nat.zero_le x),
            by simpa [min_eq_left h'] using ml h'⟩
        · have e : n + 1 - (n + 1 - x) = x := by omega
          have e' : n + 1 - (n + 1 - k) = k := by omega
          have le : n + 1 - x ≤ n + 1 - k := by omega
          exact ⟨by simpa [min_eq_left le, bN,e] using mr (Nat.zero_le (n + 1 - x)),
            by simpa [min_eq_left le,e,e'] using mr le⟩
      have s₁ : sign n m = 1 := if_pos (by change m < k; omega)
      have s₂ : sign n k =  - 1 := by simp [sign, k, h]
      have p := (bounds m (Or.inl rfl) k (by dsimp [k,mid]; omega)).1
      have q := (bounds k (Or.inr rfl) k (by dsimp [k,mid]; omega)).1
      have z := hz h
      rw [s₁] at p
      rw [s₂] at q
      change ay g k k = 0 at z
      have z₁ : d m k = 0 := by
        dsimp only [d] at p q ⊢
        rw [← hkm] at p ⊢
        unfold ay at z
        rw [show k - 1 = m by omega] at z
        omega
      have z₂ : d k k = 0 := by
        dsimp only [d] at p q ⊢
        rw [← hkm] at p
        unfold ay at z
        rw [show k - 1 = m by omega] at z
        omega
      have all (y : ℕ) (hy : y = m ∨ y = k) (he : d y k = 0) (x : ℕ) (hx : x ≤ n + 1) :
          d y x = 0 := by
        have bb := bounds y hy x hx
        rw [he, mul_zero] at bb
        have zz : sign n y * d y x = 0 := le_antisymm bb.2 bb.1
        have hs : sign n y ≠ 0 := by rcases hy with rfl | rfl <;> simp [s₁,s₂]
        exact (mul_eq_zero.mp zz).resolve_left hs
      intro x hx
      have a := all m (Or.inl rfl) z₁ x hx
      have b := all k (Or.inr rfl) z₂ x hx
      change g x (m + 1) = g x m ∧ g x (n + 1 - m) = g x m
      dsimp [d] at a b
      rw [hN, ← hkm]
      rw [← hkm] at a
      omega
    · have hk : k = m := by dsimp [m,k,mid,opp] at *; omega
      have hl : opp n = m + 1 := by dsimp [m,mid,opp] at *; omega
      have hsg : sign n m = 0 := by
        unfold sign
        rw [← show k = mid n from rfl, hk, hl]
        simp
      have all (x : ℕ) (hx : x ≤ n + 1) : d m x = 0 := by
        induction x with
        | zero => exact (ends m (by dsimp [m]; omega)).1
        | succ x ih =>
          have q := hm x m (by omega) (by dsimp [m]; omega)
          rw [hsg, mul_zero, ← step] at q
          have p := ih (by omega)
          omega
      intro x hx
      have q := all x hx
      change g x (m + 1) = g x m ∧ g x (n + 1 - m) = g x m
      have h' : n + 1 - m = m + 1 := by dsimp [m,k,mid,opp] at *; omega
      rw [h']
      exact ⟨sub_eq_zero.mp q, sub_eq_zero.mp q⟩
  exact ⟨one bd bits, one (swap_border bd) (swap_binary bits)⟩

/-- The energy of the two axial curvatures locks their difference on every
edge on which the transverse curvature changes. -/
private theorem curvature_lock {n : ℕ} {f : Plane} (bd : border n f) (bits : binary n f) :
    (∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y < n →
      ax f x (y + 1) ≠ ax f x y →
        ax f x (y + 1) - ay f x (y + 1) = ax f x y - ay f x y) ∧
    (∀ x y, 1 ≤ x → x < n → 1 ≤ y → y ≤ n →
      ay f (x + 1) y ≠ ay f x y →
        ax f (x + 1) y - ay f (x + 1) y = ax f x y - ay f x y) := by
  let u := ax f
  let w := fun x y => 1 - ay f x y
  let h := fun x y =>
    if x = 0 ∨ x = n + 1 ∨ y = 0 ∨ y = n + 1 then 1 else u x y + w x y
  have hb (x y : ℕ) (b : x = 0 ∨ x = n + 1 ∨ y = 0 ∨ y = n + 1) : h x y = 1 := if_pos b
  have hi (x y : ℕ) (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n) :
      h x y = u x y + w x y := if_neg (by omega)
  have au (x y : ℕ) (hx : 1 ≤ x) (hxn : x ≤ n) (hyn : y ≤ n + 1) : |h x y - 2*u x y| ≤ 1 := by
    by_cases b : y = 0 ∨ y = n + 1
    · have e : u x y = 0 := by
        unfold u ax
        rw [bd x y (by omega) hyn (by tauto), bd (x - 1) y (by omega) hyn (by tauto),
          bd (x + 1) y (by omega) hyn (by tauto)]
        ring
      rw [hb x y (by tauto),e]
      norm_num
    · rw [hi x y hx hxn (by omega) (by omega)]
      apply abs_le.mpr
      have := bits x y hx hxn (by omega) (by omega)
      dsimp [u,w]
      omega
  have aw (x y : ℕ) (hy : 1 ≤ y) (hyn : y ≤ n) (hxn : x ≤ n + 1) : |h x y - 2*w x y| ≤ 1 := by
    by_cases b : x = 0 ∨ x = n + 1
    · have e : w x y = 1 := by
        unfold w ay
        rw [bd x y hxn (by omega) (by tauto), bd x (y - 1) hxn (by omega) (by tauto),
          bd x (y + 1) hxn (by omega) (by tauto)]
        ring
      rw [hb x y (by tauto),e]
      norm_num
    · rw [hi x y (by omega) (by omega) hy hyn]
      apply abs_le.mpr
      have := bits x y (by omega) (by omega) hy hyn
      dsimp [u,w]
      omega
  obtain ⟨zu,zw⟩ := OMA.GridEnergy.zero_energy u w h (fun x y _ _ => hb x y) au aw (by
    intro x y _ _
    simp only [u,w,ax,ay,Nat.add_sub_cancel]
    ring)
  constructor
  · intro x y hx hxn hy hyn ne
    have e := zu (x - 1) y (by omega) (by omega)
    simp only [Nat.sub_add_cancel hx] at e
    have hz := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
    rw [hi x (y + 1) hx hxn (by omega) (by omega), hi x y hx hxn hy (by omega)] at hz
    dsimp [u,w] at hz
    omega
  · intro x y hx hxn hy hyn ne
    have e := zw x (y - 1) (by omega) (by omega)
    simp only [Nat.sub_add_cancel hy] at e
    have hz := (mul_eq_zero.mp e).resolve_left (by dsimp [w]; omega)
    rw [hi (x + 1) y (by omega) (by omega) hy hyn, hi x y hx (by omega) hy hyn] at hz
    dsimp [u,w] at hz
    omega

/-- On a run of equal horizontal curvature, the vertical curvature is constant.
If two vertical curvatures differ, the common next - row slope has zero second
difference there. Its steps at the two ends of the run then force agreement. -/
private theorem recover_bits {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (q p p' d : ℕ → ℤ)
    (bp : ∀ i, 1 ≤ i → i ≤ m → p i = 0 ∨ p i = 1)
    (bp' : ∀ i, 1 ≤ i → i ≤ m → p' i = 0 ∨ p' i = 1)
    (bq : ∀ i, 1 ≤ i → i ≤ m → q i = 0 ∨ q i = 1)
    (zero : p 0 = 0 ∧ p' 0 = 0)
    (flat : d (m + 1) = d m)
    (left : ∀ i, 1 ≤ i → i ≤ j → p i ≤ q i ∧ p' i ≤ q i)
    (right : ∀ i, j ≤ i → i ≤ m → q i ≤ p i ∧ q i ≤ p' i)
    (lock : ∀ i, 1 ≤ i → i < m → q (i + 1) = q i → p (i + 1) = p i ∧ p' (i + 1) = p' i)
    (sd : ∀ i, 1 ≤ i → i ≤ m + 1 → 0 ≤ d i - d (i - 1) ∧ d i - d (i - 1) ≤ 1)
    (sp : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ d i + p i - (d (i - 1) + p (i - 1)) ∧
      d i + p i - (d (i - 1) + p (i - 1)) ≤ 1)
    (sp' : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ d i + p' i - (d (i - 1) + p' (i - 1)) ∧
      d i + p' i - (d (i - 1) + p' (i - 1)) ≤ 1)
    (linear : ∀ i, 1 ≤ i → i ≤ m → p i ≠ p' i → 2*d i - d (i - 1) - d (i + 1) = 0) :
    ∀ i, 1 ≤ i → i ≤ m → p i = p' i := by
  have no_one_zero (a b : ℕ → ℤ)
      (ba : ∀ i, 1 ≤ i → i ≤ m → a i = 0 ∨ a i = 1)
      (bb : ∀ i, 1 ≤ i → i ≤ m → b i = 0 ∨ b i = 1)
      (a0 : a 0 = 0)
      (la : ∀ i, 1 ≤ i → i ≤ j → a i ≤ q i)
      (rb : ∀ i, j ≤ i → i ≤ m → q i ≤ b i)
      (lk : ∀ i, 1 ≤ i → i < m → q (i + 1) = q i → a (i + 1) = a i ∧ b (i + 1) = b i)
      (sa : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ d i + a i - (d (i - 1) + a (i - 1)) ∧
        d i + a i - (d (i - 1) + a (i - 1)) ≤ 1)
      (sb : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ d i + b i - (d (i - 1) + b (i - 1)) ∧
        d i + b i - (d (i - 1) + b (i - 1)) ≤ 1)
      (lin : ∀ i, 1 ≤ i → i ≤ m → a i ≠ b i → 2*d i - d (i - 1) - d (i + 1) = 0) :
      ∀ i, 1 ≤ i → i ≤ m → a i = 1 → b i = 0 → False := by
    have low (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) (ai : a i = 1) (bi : b i = 0) :
        d i - d (i - 1) = 1 - q i := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_cases one : i = 1
        · have l := la i hi (by omega)
          have qb := bq i hi him
          have ss := sa i hi him
          have dd := sd i hi (by omega)
          rw [show i - 1 = 0 by omega, a0] at ss
          rw [show i - 1 = 0 by omega] at dd ⊢
          omega
        have pred : i - 1 + 1 = i := by omega
        by_cases eq : q (i - 1) = q i
        · have e := lk (i - 1) (by omega) (by omega) (by rw [pred, eq])
          rw [pred] at e
          have aa : a (i - 1) = 1 := e.1.symm.trans ai
          have bb' : b (i - 1) = 0 := e.2.symm.trans bi
          have dh := ih (i - 1) (by omega) (by omega) (by omega) aa bb'
          have hh := lin (i - 1) (by omega) (by omega) (by omega)
          rw [pred] at hh
          omega
        · have qp := bq (i - 1) (by omega) (by omega)
          have dd := sd i hi (by omega)
          rcases bq i hi him with qi | qi
          · have ji : j < i := by
              by_contra! h
              have := la i hi h
              omega
            have r := rb (i - 1) (by omega) (by omega)
            have ss := sb i hi him
            omega
          · have ij : i < j := by
              by_contra! h
              have := rb i h him
              omega
            have l := la (i - 1) (by omega) (by omega)
            have ab := ba (i - 1) (by omega) (by omega)
            have ss := sa i hi him
            omega
    have high (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) (ai : a i = 1) (bi : b i = 0) :
        d (i + 1) - d i = q i := by
      revert hi ai bi
      apply Nat.decreasingInduction' (P := fun x => 1 ≤ x → a x = 1 → b x = 0 →
        d (x + 1) - d x = q x) (n := m) (m:=i) _ him
      · intro hm am bm
        have r := rb m hjm le_rfl
        have qb := bq m hm le_rfl
        omega
      · intro x hxm _ ih hx ax' bx'
        have succ : x + 1 - 1 = x := by omega
        by_cases eq : q (x + 1) = q x
        · have e := lk x hx hxm eq
          have aa : a (x + 1) = 1 := e.1.trans ax'
          have bb' : b (x + 1) = 0 := e.2.trans bx'
          have dh := ih (by omega) aa bb'
          have hh := lin (x + 1) (by omega) (by omega) (by omega)
          rw [succ] at hh
          omega
        · have qx := bq x hx (by omega)
          have qp := bq (x + 1) (by omega) (by omega)
          have dd := sd (x + 1) (by omega) (by omega)
          rw [succ] at dd
          rcases qx with qx | qx
          · have jx : j < x := by
              by_contra! h
              have := la x hx h
              omega
            have r := rb (x + 1) (by omega) (by omega)
            have bb' := bb (x + 1) (by omega) (by omega)
            have ss := sb (x + 1) (by omega) (by omega)
            rw [succ] at ss
            omega
          · have xj : x < j := by
              by_contra! h
              have := rb x h (by omega)
              omega
            have l := la (x + 1) (by omega) (by omega)
            have aa := ba (x + 1) (by omega) (by omega)
            have ss := sa (x + 1) (by omega) (by omega)
            rw [succ] at ss
            omega
    intro i hi him ai bi
    have l := low i hi him ai bi
    have h := high i hi him ai bi
    have z := lin i hi him (by omega)
    omega
  have a := no_one_zero p p' bp bp' zero.1 (fun i h h' => (left i h h').1)
    (fun i h h' => (right i h h').2) lock sp sp' linear
  have b := no_one_zero p' p bp' bp zero.2 (fun i h h' => (left i h h').2)
    (fun i h h' => (right i h h').1) (fun i h h' e => (lock i h h' e).symm)
    sp' sp (fun i h h' e => linear i h h' (Ne.symm e))
  intro i hi him
  rcases bp i hi him with hp | hp <;> rcases bp' i hi him with hp' | hp'
  · omega
  · exact (b i hi him hp' hp).elim
  · exact (a i hi him hp hp').elim
  · omega

/-- The central trace determines the quadrant adjoining the two zero axes. -/
private theorem quadrant {n : ℕ} (hn : 2 ≤ n) {f g : Plane}
    (fb : border n f) (gb : border n g) (fi : binary n f) (gi : binary n g)
    (trace : ∀ x ≤ n / 2, f x (n / 2) = g x (n / 2)) :
    ∀ x y, x ≤ n / 2 → y ≤ n / 2 → f x y = g x y := by
  let m := n / 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmN : m + 1 ≤ n := by dsimp [m]; omega
  have common {a : Plane} (ab : border n a) (ai : binary n a) :
      (∀ x ≤ n + 1, a x (m + 1) = a x m) ∧
      (∀ y ≤ n + 1, a (m + 1) y = a m y) ∧
      (∀ x y, 1 ≤ x → x ≤ m → 1 ≤ y → y ≤ m →
        (x ≤ y → ay a x y ≤ ax a x y) ∧ (y ≤ x → ax a x y ≤ ay a x y)) ∧
      (∀ x y, 1 ≤ x → x ≤ m + 1 → y ≤ m →
        0 ≤ (a x (y + 1) - a x y) - (a (x - 1) (y + 1) - a (x - 1) y) ∧
        (a x (y + 1) - a x y) - (a (x - 1) (y + 1) - a (x - 1) y) ≤ 1) := by
    obtain ⟨yr,xr⟩ := central_flat hn ab ai
    obtain ⟨ms, orient, _⟩ := shape n hn a ab ai
    obtain ⟨_, orient', _⟩ := shape n hn (swap a) (swap_border ab) (swap_binary ai)
    have Y (x : ℕ) (hx : x ≤ n + 1) : a x (m + 1) = a x m := (yr x hx).1
    have X (y : ℕ) (hy : y ≤ n + 1) : a (m + 1) y = a m y := (xr y hy).1
    refine ⟨Y, X, ?_, ?_⟩
    · intro x y hx hxm hy hym
      have dx : dep n x = x := by dsimp [dep,m] at *; omega
      have dy : dep n y = y := by dsimp [dep,m] at *; omega
      exact ⟨fun h => orient x y hx (by omega) hy (by omega) (by rwa [dx,dy]),
        fun h => orient' y x hy (by omega) hx (by omega) (by rwa [dx,dy])⟩
    · intro x y hx hxM hy
      by_cases ex : x = m + 1
      · subst x
        rw [X (y + 1) (by omega), X y (by omega), Nat.add_sub_cancel]
        omega
      by_cases ey : y = m
      · subst y
        rw [Y x (by omega), Y (x - 1) (by omega)]
        omega
      have s (z : ℕ) (hz : z < m) : sign n z = 1 := by
        unfold sign
        rw [if_pos (by dsimp [mid,m] at *; omega)]
      have q := ms (x - 1) y (by omega) (by omega)
      rw [s (x - 1) (by omega), s y (by omega), one_mul] at q
      simp only [mix, Nat.sub_add_cancel hx] at q
      omega
  obtain ⟨fy,fx,fo,fs⟩ := common fb fi
  obtain ⟨gy,gx,go,gs⟩ := common gb gi
  obtain ⟨flv,flh⟩ := curvature_lock fb fi
  obtain ⟨glv,glh⟩ := curvature_lock gb gi
  have col0 (a : Plane) (ab : border n a) (y : ℕ) (hy : 1 ≤ y) (hyN : y ≤ n) :
      ay a 0 y = 0 := by
    unfold ay
    rw [ab 0 y (by omega) (by omega) (by tauto),
      ab 0 (y - 1) (by omega) (by omega) (by tauto),
      ab 0 (y + 1) (by omega) (by omega) (by tauto)]
    ring
  have extend (y : ℕ) (hy : y ≤ m + 1) (h : ∀ x ≤ m, f x y = g x y) :
      ∀ x ≤ m + 1, f x y = g x y := by
    intro x hx
    by_cases h' : x ≤ m
    · exact h x h'
    · have ex : x = m + 1 := by omega
      rw [ex, fx y (by omega), gx y (by omega), h m le_rfl]
  have row (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m)
      (equal : ∀ y, j ≤ y → y ≤ m + 1 → ∀ x ≤ m, f x y = g x y) :
      ∀ x ≤ m, f x (j - 1) = g x (j - 1) := by
    have E (x y : ℕ) (hx : x ≤ m + 1) (hy : j ≤ y) (hy' : y ≤ m + 1) :
        f x y = g x y := extend y hy' (equal y hy hy') x hx
    let q := fun x => ax f x j
    let p := fun x => ay f x j
    let p' := fun x => ay g x j
    let d := fun x => f x (j + 1) - f x j
    have Q (x : ℕ) (hx : x ≤ m) : q x = ax g x j := by
      unfold q ax
      rw [E x j (by omega) le_rfl (by omega),
        E (x - 1) j (by omega) le_rfl (by omega),
        E (x + 1) j (by omega) le_rfl (by omega)]
    have D (x : ℕ) (hx : x ≤ m + 1) : d x = g x (j + 1) - g x j := by
      unfold d
      rw [E x j hx le_rfl (by omega), E x (j + 1) hx (by omega) (by omega)]
    have hlock (x : ℕ) (hx : 1 ≤ x) (hxm : x < m) (e : q (x + 1) = q x) :
        p (x + 1) = p x ∧ p' (x + 1) = p' x := by
      constructor
      · by_contra ne
        have h := flh x j hx (by omega) hj (by omega) ne
        change q (x + 1) - p (x + 1) = q x - p x at h
        omega
      · by_contra ne
        have h := glh x j hx (by omega) hj (by omega) ne
        rw [← Q (x + 1) (by omega), ← Q x (by omega)] at h
        change q (x + 1) - p' (x + 1) = q x - p' x at h
        omega
    have hlinear (x : ℕ) (hx : 1 ≤ x) (hxm : x ≤ m) (ne : p x ≠ p' x) :
        2*d x - d (x - 1) - d (x + 1) = 0 := by
      have eq : ax f x (j + 1) = ax f x j := by
        by_cases jm : j = m
        · subst j
          unfold ax
          rw [fy x (by omega), fy (x - 1) (by omega), fy (x + 1) (by omega)]
        · by_contra neq
          have nx : ax f x (j + 1) = ax g x (j + 1) := by
            unfold ax
            rw [E x (j + 1) (by omega) (by omega) (by omega),
              E (x - 1) (j + 1) (by omega) (by omega) (by omega),
              E (x + 1) (j + 1) (by omega) (by omega) (by omega)]
          have ny : ay f x (j + 1) = ay g x (j + 1) := by
            unfold ay
            rw [Nat.add_sub_cancel, E x j (by omega) le_rfl (by omega),
              E x (j + 1) (by omega) (by omega) (by omega),
              E x (j + 1 + 1) (by omega) (by omega) (by omega)]
          have a := flv x j hx (by omega) hj (by omega) neq
          have neqg : ax g x (j + 1) ≠ ax g x j := by
            rw [← nx, ← Q x hxm]
            exact neq
          have b := glv x j hx (by omega) hj (by omega) neqg
          rw [← nx, ← ny, ← Q x hxm] at b
          change ax f x (j + 1) - ay f x (j + 1) = q x - p x at a
          change ax f x (j + 1) - ay f x (j + 1) = q x - p' x at b
          omega
      unfold ax at eq
      dsimp [d]
      omega
    have int_bit {a : ℤ} (h : 0 ≤ a ∧ a ≤ 1) : a = 0 ∨ a = 1 := by omega
    have hl := recover_bits (m := m) (j := j) hj hjm q p p' d
      (fun x hx hxm => int_bit (fi x j hx (by omega) hj (by omega)).2)
      (fun x hx hxm => int_bit (gi x j hx (by omega) hj (by omega)).2)
      (fun x hx hxm => int_bit (fi x j hx (by omega) hj (by omega)).1)
      ⟨col0 f fb j hj (by omega), col0 g gb j hj (by omega)⟩
      (by unfold d; rw [fx (j + 1) (by omega), fx j (by omega)])
      (by
        intro x hx hxj
        exact ⟨(fo x j hx (by omega) hj hjm).1 hxj,
          by rw [Q x (by omega)]; exact (go x j hx (by omega) hj hjm).1 hxj⟩)
      (by
        intro x hjx hxm
        exact ⟨(fo x j (by omega) hxm hj hjm).2 hjx,
          by rw [Q x hxm]; exact (go x j (by omega) hxm hj hjm).2 hjx⟩)
      hlock (fun x hx hxm => fs x j hx hxm hjm)
      (by
        intro x hx hxm
        have h := fs x (j - 1) hx (by omega) (by omega)
        rw [Nat.sub_add_cancel hj] at h
        unfold d p ay
        constructor <;> omega)
      (by
        intro x hx hxm
        have h := gs x (j - 1) hx (by omega) (by omega)
        rw [Nat.sub_add_cancel hj] at h
        rw [D x (by omega), D (x - 1) (by omega)]
        unfold p' ay
        constructor <;> omega)
      hlinear
    intro x hx
    by_cases h0 : x = 0
    · subst x
      rw [fb 0 (j - 1) (by omega) (by omega) (by tauto),
        gb 0 (j - 1) (by omega) (by omega) (by tauto)]
    have h := hl x (by omega) hx
    unfold p p' ay at h
    rw [E x j (by omega) le_rfl (by omega), E x (j + 1) (by omega) (by omega) (by omega)] at h
    omega
  have descend (j : ℕ) (hj : j ≤ m) :
      ∀ y, j ≤ y → y ≤ m + 1 → ∀ x ≤ m, f x y = g x y := by
    apply Nat.decreasingInduction' (P := fun j =>
      ∀ y, j ≤ y → y ≤ m + 1 → ∀ x ≤ m, f x y = g x y) (n := m) (m:=j) _ hj
    · intro y hym hy x hx
      have tr := trace x hx
      by_cases e : y = m
      · rwa [e]
      · rw [show y = m + 1 by omega, fy x (by omega), gy x (by omega)]
        exact tr
    · intro i him _ ih y hy hy' x hx
      by_cases e : y = i
      · rw [e]
        simpa only [Nat.add_sub_cancel] using row (i + 1) (by omega) (by omega) ih x hx
      · exact ih y (by omega) hy' x hx
  intro x y hx hy
  exact descend y hy y le_rfl (by omega) x hx

private def flip (n : ℕ) (f : Plane) : Plane := fun x y => f x (n + 1 - y)

private theorem flip_border {n : ℕ} {f : Plane} (b : border n f) : border n (flip n f) := by
  intro x y hx hy h
  exact b x (n + 1 - y) hx (by omega) (by omega)

private theorem flip_binary {n : ℕ} {f : Plane} (b : binary n f) : binary n (flip n f) := by
  intro x y hx hxn hy hyn
  have B := b x (n + 1 - y) hx hxn (by omega) (by omega)
  refine ⟨B.1, ?_⟩
  have e : ay (flip n f) x y = ay f x (n + 1 - y) := by
    unfold ay flip
    rw [show n + 1 - (y - 1) = n + 1 - y + 1 by omega, show n + 1 - (y + 1) = n + 1 - y - 1 by omega]
    ring
  exact e.symm ▸ B.2

private theorem half {n : ℕ} (hn : 2 ≤ n) {f g : Plane}
    (fb : border n f) (gb : border n g) (fi : binary n f) (gi : binary n g)
    (trace : ∀ x ≤ n / 2, f x (n / 2) = g x (n / 2)) :
    ∀ x y, x ≤ n / 2 → y ≤ n + 1 → f x y = g x y := by
  let m := n / 2
  have af := (central_flat hn fb fi).1
  have ag := (central_flat hn gb gi).1
  have ft : ∀ x ≤ m, flip n f x m = flip n g x m := by
    intro x hx
    unfold flip
    rw [(af x (by dsimp [m] at *; omega)).2, (ag x (by dsimp [m] at *; omega)).2]
    exact trace x hx
  have near := quadrant hn fb gb fi gi trace
  have far := quadrant hn (flip_border fb) (flip_border gb) (flip_binary fi) (flip_binary gi) ft
  intro x y hx hy
  by_cases a : y ≤ m
  · exact near x y hx a
  by_cases b : n + 1 - m ≤ y
  · have eq := far x (n + 1 - y) hx (by dsimp [m] at *; omega)
    dsimp [flip] at eq
    rwa [show n + 1 - (n + 1 - y) = y by omega] at eq
  have e : y = n / 2 + 1 := by dsimp [m] at *; omega
  rw [e, (af x (by dsimp [m] at *; omega)).1, (ag x (by dsimp [m] at *; omega)).1]
  exact trace x hx

private theorem square {n : ℕ} (hn : 2 ≤ n) {f g : Plane}
    (fb : border n f) (gb : border n g) (fi : binary n f) (gi : binary n g)
    (trace : ∀ x ≤ n / 2, f x (n / 2) = g x (n / 2)) :
    ∀ x y, x ≤ n + 1 → y ≤ n + 1 → f x y = g x y := by
  let m := n / 2
  have midline : ∀ y ≤ n + 1, f m y = g m y :=
    fun y hy => half hn fb gb fi gi trace m y le_rfl hy
  have near := half hn (swap_border fb) (swap_border gb) (swap_binary fi) (swap_binary gi)
    (fun y hy => midline y (by dsimp [m] at *; omega))
  have far := half hn (swap_border (flip_border fb)) (swap_border (flip_border gb))
    (swap_binary (flip_binary fi)) (swap_binary (flip_binary gi))
    (fun y _ => midline (n + 1 - y) (Nat.sub_le ..))
  intro x y hx hy
  by_cases a : y ≤ m
  · exact near y x a hx
  by_cases b : n + 1 - m ≤ y
  · have eq := far (n + 1 - y) x (by dsimp [m] at *; omega) hx
    dsimp [swap,flip] at eq
    rwa [show n + 1 - (n + 1 - y) = y by omega] at eq
  have e : y = n / 2 + 1 := by dsimp [m] at *; omega
  rw [e, ((central_flat hn fb fi).1 x hx).1, ((central_flat hn gb gi).1 x hx).1]
  exact near m x le_rfl hx

open OMA.S_oeis_a395110 in
private theorem solution_aux : OMA.R_oeis_a395110_R1.H2 := by
  intro n hn u v ub ul vb vl _ _ _ trace
  have to_border (q : ℕ × ℕ → ℤ)
      (b : ∀ i j : ℕ, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → q (i,j) = 0) :
      border n (fun x y => q (x,y)) :=
    fun x y _ _ h => b x y (by omega)
  have to_binary (q : ℕ × ℕ → ℤ) (b : border n (fun x y => q (x,y)))
      (l : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → lap q i j ∈ ({0,1,2}:Set ℤ)) :
      binary n (fun x y => q (x,y)) := by
    apply OMA.GridEnergy.axial_binary b
    intro i j hi hin hj hjn
    have e := l i j hi hin hj hjn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, lap] at e
    omega
  have b := to_border u ub
  have b' := to_border v vb
  have t : ∀ x ≤ n / 2, u (x,n / 2) = v (x,n / 2) := by
    intro x hx
    by_cases h : x = 0
    · subst x
      rw [ub 0 (n / 2) (by omega), vb 0 (n / 2) (by omega)]
    · simpa only [Nat.sub_add_cancel (show 1 ≤ x by omega)] using trace ⟨x - 1, by omega⟩
  have e := square hn b b' (to_binary u b ul) (to_binary v b' vl) t
  funext p
  obtain ⟨x,y⟩ := p
  by_cases h : 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n
  · exact e x y (by omega) (by omega)
  · rw [ub x y h, vb x y h]

end OMA.GridTrace

theorem OMA.solution : OMA.R_oeis_a395110_R1.H2 :=
  OMA.GridTrace.solution_aux
