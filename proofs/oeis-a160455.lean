import OMAStatements.S_oeis_a160455

/-!
OEIS A160455. Colin Barker's conjectured generating function for the number
of triangles made using all the rods of lengths 1 through n.

The construction of the three sets of rods follows Hagen von Eitzen,
How to Build Triangles from Integers, Theorem 1 and Corollary 3
(http://www.von-eitzen.de/math/trianglesticks.pdf). The count for each
perimeter is derived by a bijection below. Its fourth-degree formula on
each residue class modulo 24 gives the formal power series identity.

Source of the conjecture: https://oeis.org/A160455
-/

namespace RodTriangle

open OMA.S_oeis_a160455

/- Theorem 1 and Corollary 3 of Hagen von Eitzen, “How to Build Triangles from
Integers” (2009), give this characterization for three bins. Here the induction
removes the longest rod from a bin that will retain at least three units. -/

private theorem rotate {n x y z : ℕ} (h : Buildable n x y z) : Buildable n y z x := by
  obtain ⟨A, B, C, hab, hac, hbc, allRods, hx, hy, hz⟩ := h
  refine ⟨B,C,A,hbc,hab.symm,hac.symm,?_,hy,hz,hx⟩
  simpa only [Finset.union_comm, Finset.union_assoc, Finset.union_left_comm] using allRods

private theorem putFirst {n x y z : ℕ} (h : Buildable n x y z) :
    Buildable (n+1) (x+(n+1)) y z := by
  obtain ⟨A, B, C, hab, hac, hbc, allRods, hx, hy, hz⟩ := h
  have fresh : n+1 ∉ A ∪ B ∪ C := by rw [allRods]; simp
  simp only [Finset.mem_union, not_or] at fresh
  refine ⟨insert (n+1) A, B, C, Finset.disjoint_insert_left.mpr ⟨fresh.1.2,hab⟩,
    Finset.disjoint_insert_left.mpr ⟨fresh.2,hac⟩, hbc, ?_, ?_, hy, hz⟩
  · rw [Finset.insert_union, Finset.insert_union, allRods]
    exact Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := n) (Nat.succ_pos n)
  · rw [Finset.sum_insert fresh.1.1, hx, Nat.add_comm]

private theorem putSecond {n x y z : ℕ} (h : Buildable n x y z) :
    Buildable (n+1) x (y+(n+1)) z := rotate (rotate (putFirst (rotate h)))

private theorem putThird {n x y z : ℕ} (h : Buildable n x y z) :
    Buildable (n+1) x y (z+(n+1)) := rotate (putFirst (rotate (rotate h)))

private def attainable : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,x,y,z => decide (x = 0 ∧ y = 0 ∧ z = 0)
  | n+1,x,y,z =>
    (decide (n+1 ≤ x) && attainable n (x-(n+1)) y z) ||
    ((decide (n+1 ≤ y) && attainable n x (y-(n+1)) z) ||
     (decide (n+1 ≤ z) && attainable n x y (z-(n+1))))

private theorem attainable_sound (n x y z : ℕ)
    (h : attainable n x y z = true) : Buildable n x y z := by
  induction n generalizing x y z with
  | zero =>
    simp only [attainable, decide_eq_true_eq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨∅, ∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    simp only [attainable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hx,h⟩ | ⟨hy,h⟩ | ⟨hz,h⟩
    · simpa only [Nat.sub_add_cancel hx] using putFirst (ih _ _ _ h)
    · simpa only [Nat.sub_add_cancel hy] using putSecond (ih _ _ _ h)
    · simpa only [Nat.sub_add_cancel hz] using putThird (ih _ _ _ h)

private abbrev admissible (x y z : ℕ) : Prop :=
  (x ≠ 1 ∨ y ≠ 1) ∧ (x ≠ 1 ∨ z ≠ 1) ∧ (y ≠ 1 ∨ z ≠ 1) ∧
  (x ≠ 2 ∨ y ≠ 2) ∧ (x ≠ 2 ∨ z ≠ 2) ∧ (y ≠ 2 ∨ z ≠ 2)

/-- Only the first two sums are enumerated; the third is fixed by the perimeter. -/
private theorem small_certificate : ∀ (n : Fin 7) (x y : Fin 22),
    4 ≤ n.val → x.val+y.val ≤ n.val*(n.val+1)/2 →
    admissible x.val y.val (n.val*(n.val+1)/2-(x.val+y.val)) →
    attainable n.val x.val y.val (n.val*(n.val+1)/2-(x.val+y.val)) = true := by
  decide +kernel

private theorem small_build (n x y z : ℕ) (hn : 4 ≤ n) (hu : n ≤ 6)
    (hs : x+y+z = n*(n+1)/2) (ha : admissible x y z) : Buildable n x y z := by
  have ht : n*(n+1)/2 ≤ 21 := by interval_cases n <;> decide
  have hz : n*(n+1)/2 - (x+y) = z := by omega
  apply attainable_sound
  have hxy : x+y ≤ n*(n+1)/2 := by omega
  have h := small_certificate ⟨n, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ hn hxy
  change admissible x y (n*(n+1)/2-(x+y)) → attainable n x y (n*(n+1)/2-(x+y)) = true at h
  rw [hz] at h
  exact h ha

private theorem total_step (n : ℕ) :
    (n+1)*(n+2)/2 = n*(n+1)/2+(n+1) := by
  rw [show (n+1)*(n+2) = n*(n+1)+(n+1)*2 by ring, Nat.add_mul_div_right _ _ (by decide)]

private theorem build_admissible (n : ℕ) (hn : 4 ≤ n) :
    ∀ x y z : ℕ, x+y+z = n*(n+1)/2 → admissible x y z → Buildable n x y z := by
  induction n, hn using Nat.le_induction with
  | base => exact fun x y z hs ha => small_build 4 x y z (by decide) (by decide) hs ha
  | succ n hn ih =>
    intro x y z hs ha
    by_cases hu : n+1 ≤ 6
    · exact small_build (n+1) x y z (by omega) hu hs ha
    change x+y+z = (n+1)*(n+2)/2 at hs
    have hn6 : 6 ≤ n := by omega
    have hg : 6*(n+3)+2 ≤ (n+1)*(n+2) := by
      nlinarith [Nat.mul_le_mul_right (n+3) hn6]
    have hbig : n+1+3 ≤ x ∨ n+1+3 ≤ y ∨ n+1+3 ≤ z := by omega
    have total := total_step n
    rcases hbig with hx | hy | hz
    · have safe : admissible (x-(n+1)) y z := by unfold admissible at *; omega
      have h := putFirst (ih (x-(n+1)) y z (by omega) safe)
      simpa only [Nat.sub_add_cancel (show n+1 ≤ x by omega)] using h
    · have safe : admissible x (y-(n+1)) z := by unfold admissible at *; omega
      have h := putSecond (ih x (y-(n+1)) z (by omega) safe)
      simpa only [Nat.sub_add_cancel (show n+1 ≤ y by omega)] using h
    · have safe : admissible x y (z-(n+1)) := by unfold admissible at *; omega
      have h := putThird (ih x y (z-(n+1)) (by omega) safe)
      simpa only [Nat.sub_add_cancel (show n+1 ≤ z by omega)] using h

theorem canBuild (n x y z : ℕ) (hn : 4 ≤ n) (hz : 0 < z) (hzy : z ≤ y)
    (hyx : y ≤ x) (htri : x < y+z) (hs : x+y+z = n*(n+1)/2) :
    Buildable n x y z := by
  have hper : 20 ≤ n*(n+1) := by
    calc 20 = 4*5 := by decide
         _ ≤ n*(n+1) := Nat.mul_le_mul hn (by omega)
  apply build_admissible n hn x y z hs
  unfold admissible
  omega

end RodTriangle

namespace RodTriangle

/-- Ordered integer triangles with the given perimeter. -/
def triSet (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (p + 1) ×ˢ Finset.range (p + 1) ×ˢ Finset.range (p + 1)).filter
    fun t => 0 < t.2.2 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧
      t.1 < t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 = p

private def trianglePairs (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun t =>
    3 * t.1 + 2 * t.2 ≤ k

theorem mem_triSet_iff {p a b c : ℕ} :
    (a,b,c) ∈ triSet p ↔
      0 < c ∧ c ≤ b ∧ b ≤ a ∧ a < b+c ∧ a+b+c = p := by
  simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem mem_trianglePairs {k u v : ℕ} :
    (u,v) ∈ trianglePairs k ↔ 3*u + 2*v ≤ k := by
  simp only [trianglePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The first coordinate records half the excess of the shorter sides beyond
the smallest admissible excess of this parity. The second records the gap
between the two longer sides. -/
private theorem triangle_pair_equiv (k s : ℕ) (hs : s = 1 ∨ s = 2) :
    (triSet (2*k + 3*s)).card = (trianglePairs k).card := by
  apply Finset.card_bij'
    (fun t _ => ((t.2.1+t.2.2-t.1-s)/2, t.1-t.2.1))
    (fun t _ => (k+s-t.1, k+s-t.1-t.2, 2*t.1+s+t.2))
  · rintro ⟨a,b,c⟩ h
    apply mem_trianglePairs.mpr
    obtain ⟨hc, hcb, hba, ht, hp⟩ := mem_triSet_iff.mp h
    dsimp
    rcases hs with rfl | rfl <;> omega
  · rintro ⟨u,v⟩ h
    apply mem_triSet_iff.mpr
    have hz := mem_trianglePairs.mp h
    dsimp
    rcases hs with rfl | rfl <;> omega
  · rintro ⟨a,b,c⟩ h
    obtain ⟨hc, hcb, hba, ht, hp⟩ := mem_triSet_iff.mp h
    simp only [Prod.mk.injEq]
    rcases hs with rfl | rfl <;> omega
  · rintro ⟨u,v⟩ h
    have hz := mem_trianglePairs.mp h
    simp only [Prod.mk.injEq]
    rcases hs with rfl | rfl <;> omega

/-- Increasing k by three translates every old pair by one in u, and adds
one new row with u = 0. -/
private theorem triangle_pairs_add_three (k : ℕ) :
    (trianglePairs (k+3)).card = (trianglePairs k).card + ((k+3)/2+1) := by
  let liftPair : ℕ × ℕ → ℕ × ℕ := fun t => (t.1+1, t.2)
  let firstRow : ℕ → ℕ × ℕ := fun v => (0,v)
  let rowIndices := Finset.range ((k+3)/2+1)
  have eq : trianglePairs (k+3) =
      (trianglePairs k).image liftPair ∪ rowIndices.image firstRow := by
    ext ⟨u,v⟩
    cases u with
    | zero =>
      simp [mem_trianglePairs, liftPair, firstRow, rowIndices]
      omega
    | succ u =>
      simp [mem_trianglePairs, liftPair, firstRow, rowIndices, Prod.exists]
      omega
  have dis : Disjoint ((trianglePairs k).image liftPair) (rowIndices.image firstRow) := by
    rw [Finset.disjoint_left]
    intro t ht hr
    obtain ⟨⟨u,v⟩, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hr
    have hw := congrArg Prod.fst hy
    simp [firstRow, liftPair] at hw
  have il : Function.Injective liftPair := by
    rintro ⟨u,v⟩ ⟨x,y⟩ h
    simpa [liftPair] using h
  have ir : Function.Injective firstRow := by
    intro u v h
    exact congrArg Prod.snd h
  rw [eq, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ il,
    Finset.card_image_of_injective _ ir, Finset.card_range]

private theorem triangle_pairs_closed (k : ℕ) :
    (trianglePairs k).card = ((k+3)^2 + 6)/12 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 6
    · interval_cases k <;> decide
    · obtain ⟨j,rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
      rw [show j+6 = (j+3)+3 by omega, triangle_pairs_add_three, triangle_pairs_add_three,
        ih j (by omega)]
      have expand : (j+3+3+3)^2 + 6 = (j+3)^2 + 6 + 12*(j+6) := by ring
      rw [expand]
      omega

theorem triCard (p : ℕ) :
    (triSet p).card = (((if p % 2 = 0 then p else p + 3)^2 + 24)/48) := by
  by_cases small : p < 6
  · interval_cases p <;> decide
  · have scaled (k : ℕ) : ((k+3)^2+6)/12 = ((2*k+6)^2+24)/48 := by
      have he : (2*k+6)^2+24 = 4*((k+3)^2+6) := by ring
      rw [he]
      omega
    by_cases even : p % 2 = 0
    · simp only [even, if_true]
      obtain ⟨k,rfl⟩ : ∃ k, p = 2*k+3*2 := ⟨(p-6)/2, by omega⟩
      rw [triangle_pair_equiv k 2 (Or.inr rfl), triangle_pairs_closed]
      exact scaled k
    · simp only [even, if_false]
      obtain ⟨k,rfl⟩ : ∃ k, p = 2*k+3*1 := ⟨(p-3)/2, by omega⟩
      rw [triangle_pair_equiv k 1 (Or.inl rfl), triangle_pairs_closed]
      simpa only [show 2*k+3*1+3 = 2*k+6 by omega] using scaled k

end RodTriangle

namespace RodTriangle

open Finset OMA.S_oeis_a160455

theorem rodTotal (n : ℕ) : ∑ i ∈ Icc 1 n, i = n * (n + 1) / 2 := by
  have hr : Icc 1 n = (range (n + 1)).erase 0 := by
    ext i
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  rw [hr]
  have h := sum_erase_add (range (n + 1)) (fun i : ℕ => i)
    (show 0 ∈ range (n + 1) by simp)
  simpa [sum_range_id, Nat.mul_comm] using h

theorem rodPerimeter {n x y z : ℕ} (h : Buildable n x y z) :
    x + y + z = n * (n + 1) / 2 := by
  obtain ⟨A, B, C, hAB, hAC, hBC, hu, rfl, rfl, rfl⟩ := h
  rw [← sum_union hAB, ← sum_union (disjoint_union_left.mpr ⟨hAC, hBC⟩), hu, rodTotal]

theorem longestRod {n x y z : ℕ} (hz : z ≤ y) (hy : y ≤ x) (hb : Buildable n x y z) :
    n ≤ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  obtain ⟨A, B, C, _, _, _, hu, rfl, rfl, rfl⟩ := hb
  have hmem : n ∈ A ∪ B ∪ C := hu ▸ mem_Icc.mpr ⟨hn, le_rfl⟩
  have hsum : ∀ (D : Finset ℕ), n ∈ D → n ≤ ∑ i ∈ D, i := fun D hd =>
    single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
  simp only [mem_union] at hmem
  rcases hmem with (h | h) | h
  · exact hsum A h
  · exact (hsum B h).trans hy
  · exact (hsum C h).trans (hz.trans hy)

theorem fewRods {n : ℕ} (hn : n < 4) : a n = 0 := by
  classical
  unfold a
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y, z⟩ hm
  obtain ⟨_, hz, hzy, hyx, htri, hb⟩ := mem_filter.mp hm
  have ht := rodPerimeter hb
  have hm := longestRod hzy hyx hb
  change x + y + z = n * (n + 1) / 2 at ht
  change n ≤ x at hm
  change x < y + z at htri
  interval_cases n <;> norm_num at ht <;> omega

end RodTriangle

namespace RodTriangle

def closedCount (n : ℕ) : ℕ :=
  if n < 4 then 0 else
    let p := n * (n + 1) / 2
    (((if p % 2 = 0 then p else p + 3) ^ 2 + 24) / 48)

private def adj (t : ℕ) : ℕ := if t % 2 = 0 then t else t + 3

private theorem adj_even (t : ℕ) : 2 * (adj t / 2) = adj t := by
  unfold adj
  split <;> omega

private theorem adj_add (t u : ℕ) : adj (t + 12 * u) = adj t + 12 * u := by
  unfold adj
  rw [show (t + 12 * u) % 2 = t % 2 by omega]
  split <;> omega

/-- On each residue class modulo 24 the count is quartic after the four initial indices. -/
private theorem shift_count (k s : ℕ) (hs : 4 ≤ s) :
    closedCount (24*k+s) = closedCount s +
      (adj (s*(s+1)/2) / 2) * (k*(24*k+2*s+1)) + 3*(k*(24*k+2*s+1))^2 := by
  let t := s*(s+1)/2
  let u := k*(24*k+2*s+1)
  have htri : (24*k+s)*(24*k+s+1)/2 = t + 12*u := by
    have h : (24*k+s)*(24*k+s+1) = s*(s+1) + 2*(12*u) := by dsimp [u]; ring
    dsimp [t]
    rw [h]
    omega
  have he := congrArg (fun v : ℕ => v * u) (adj_even t)
  have hx : (adj t + 12*u)^2 + 24 =
      (adj t)^2 + 24 + 48*((adj t/2)*u+3*u^2) := by
    change 2 * (adj t / 2) * u = adj t * u at he
    nlinarith only [he]
  unfold closedCount
  rw [if_neg (by omega : ¬24*k+s<4), if_neg (by omega : ¬s<4)]
  change ((adj ((24*k+s)*(24*k+s+1)/2))^2+24)/48 =
    ((adj t)^2+24)/48 + adj t / 2 * u + 3*u^2
  rw [htri, adj_add, hx]
  omega

private theorem step_count (n : ℕ) (hn : 4 ≤ n) :
    (closedCount (n+120) : ℤ) =
      5 * (closedCount (n+96) : ℤ) - 10 * (closedCount (n+72) : ℤ) +
      10 * (closedCount (n+48) : ℤ) - 5 * (closedCount (n+24) : ℤ) + (closedCount n : ℤ) := by
  rw [show n+120 = 24*5+n by omega, show n+96 = 24*4+n by omega,
    show n+72 = 24*3+n by omega, show n+48 = 24*2+n by omega, show n+24 = 24*1+n by omega,
    shift_count 5 n hn, shift_count 4 n hn, shift_count 3 n hn, shift_count 2 n hn, shift_count 1 n hn]
  push_cast
  ring

private def den : List ℤ := [1,-4,9,-17,27,-37,47,-55,59,-59,55,-47,37,-27,17,-9,4,-1]

private def num : List ℤ := [0,0,0,0,2,-1,2,-3,6,-5,8,-9,11,-11,11,-10,10,-8,5,-3,1]

private def conv : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: _, 0 => (closedCount 0 : ℤ) * c
  | c :: cs, n+1 => (closedCount (n+1) : ℤ) * c + conv cs n

private def get : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, n+1 => get cs n

private theorem conv_step (cs : List ℤ) (n : ℕ) (hn : cs.length + 4 ≤ n) :
    conv cs (n+120) = 5 * conv cs (n+96) - 10 * conv cs (n+72) +
      10 * conv cs (n+48) - 5 * conv cs (n+24) + conv cs n := by
  induction cs generalizing n with
  | nil => simp [conv]
  | cons c cs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have h₁ := step_count (n+1) (by simp only [List.length_cons] at hn; omega)
      have h₂ := ih n (by simp only [List.length_cons] at hn; omega)
      simp only [conv]
      linear_combination c * h₁ + h₂

private theorem get_zero (cs : List ℤ) (n : ℕ) (hn : cs.length ≤ n) : get cs n = 0 := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    cases n with
    | zero => simp at hn
    | succ n => exact ih n (by simpa using hn)

/-- The recurrence advances by 120 indices. Beyond the initial segment the numerator vanishes. -/
private theorem initial : (List.range 144).all (fun n => decide (conv den n = get num n)) = true := by
  decide +kernel

private theorem coeffs_correct (m : ℕ) : conv den m = get num m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 144
    · exact of_decide_eq_true ((List.all_eq_true.mp initial) m (List.mem_range.mpr hm))
    · obtain ⟨n, rfl⟩ : ∃ n, m = n+120 := ⟨m-120, by omega⟩
      have hn : 24 ≤ n := by omega
      have hden : den.length = 18 := by decide
      have hnum : num.length = 21 := by decide
      have hz (t : ℕ) (ht : 21 ≤ t) : get num t = 0 := get_zero num t (by omega)
      have hc (t : ℕ) (ht : n ≤ t) (hu : t < n + 120) : conv den t = 0 := (ih _ hu).trans (hz _ (by omega))
      rw [conv_step den n (by omega), hc (n+96) (by omega) (by omega), hc (n+72) (by omega) (by omega),
        hc (n+48) (by omega) (by omega), hc (n+24) (by omega) (by omega), hc n (by omega) (by omega),
        hz (n+120) (by omega)]
      norm_num

private def horner {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | c :: cs => (c : R) + horner x cs * x

open PowerSeries

private theorem coef_mulX_zero (F : PowerSeries ℚ) : coeff 0 (F * X) = 0 := by
  simp [coeff_zero_eq_constantCoeff]

private theorem coef_mulX_succ (F : PowerSeries ℚ) (n : ℕ) : coeff (n+1) (F * X) = coeff n F := by
  simpa only [pow_one] using coeff_mul_X_pow F 1 n

private theorem coeff_int (c : ℤ) (n : ℕ) : coeff n (c : PowerSeries ℚ) = if n=0 then (c:ℚ) else 0 := by
  simpa only [map_intCast] using coeff_C n (c:ℚ)

private theorem coeff_mul_int (F : PowerSeries ℚ) (c : ℤ) (n : ℕ) :
    coeff n (F * (c : PowerSeries ℚ)) = coeff n F * (c:ℚ) := by
  simpa only [map_intCast] using coeff_mul_C n F (c:ℚ)

private theorem coeff_horner (cs : List ℤ) (n : ℕ) :
    coeff n (horner (X : PowerSeries ℚ) cs) = (get cs n : ℚ) := by
  induction cs generalizing n with
  | nil => simp [horner, get]
  | cons c cs ih =>
    cases n with
    | zero => simp [horner, get]
    | succ n => simp only [horner, get, map_add, coeff_int, Nat.succ_ne_zero, if_false, zero_add, coef_mulX_succ, ih]

private theorem coeff_conv (cs : List ℤ) (n : ℕ) :
    coeff n ((PowerSeries.mk fun m => (closedCount m : ℚ)) * horner X cs) = (conv cs n : ℚ) := by
  induction cs generalizing n with
  | nil => simp [horner, conv]
  | cons c cs ih =>
    cases n with
    | zero =>
      simp only [horner, conv, mul_add, ← mul_assoc, map_add, coeff_mul_int, coeff_mk,
        coef_mulX_zero, add_zero, Int.cast_mul, Int.cast_natCast]
    | succ n =>
      simp only [horner, conv, mul_add, ← mul_assoc, map_add, coeff_mul_int, coeff_mk, coef_mulX_succ,
        ih, Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem closedSeries :
    (PowerSeries.mk fun n => (closedCount n : ℚ)) *
        ((1 - X) ^ 5 * (1 + X ^ 2) ^ 3 * (1 + X + X ^ 2) * (1 + X ^ 4)) =
      X ^ 4 * (2 - X + 2 * X ^ 2 - 3 * X ^ 3 + 6 * X ^ 4 - 5 * X ^ 5 + 8 * X ^ 6 - 9 * X ^ 7 +
        11 * X ^ 8 - 11 * X ^ 9 + 11 * X ^ 10 - 10 * X ^ 11 + 10 * X ^ 12 - 8 * X ^ 13 +
        5 * X ^ 14 - 3 * X ^ 15 + X ^ 16) := by
  have hd : ((1 - X) ^ 5 * (1 + X ^ 2) ^ 3 * (1 + X + X ^ 2) * (1 + X ^ 4) : PowerSeries ℚ) =
      horner X den := by norm_num [horner, den]; ring
  have hnum : (X ^ 4 * (2 - X + 2 * X ^ 2 - 3 * X ^ 3 + 6 * X ^ 4 - 5 * X ^ 5 + 8 * X ^ 6 - 9 * X ^ 7 +
      11 * X ^ 8 - 11 * X ^ 9 + 11 * X ^ 10 - 10 * X ^ 11 + 10 * X ^ 12 - 8 * X ^ 13 +
      5 * X ^ 14 - 3 * X ^ 15 + X ^ 16) : PowerSeries ℚ) = horner X num := by norm_num [horner, num]; ring
  rw [hd, hnum]
  ext n
  rw [coeff_conv, coeff_horner, coeffs_correct]

end RodTriangle

namespace RodTriangle

open OMA.S_oeis_a160455

theorem largeTriangleCount {n : ℕ} (hn : 4 ≤ n) :
    a n = (triSet (n * (n + 1) / 2)).card := by
  classical
  unfold a triSet
  apply congrArg Finset.card
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hbox, hz, hzy, hyx, ht, hb⟩
    exact ⟨hbox, hz, hzy, hyx, ht, rodPerimeter hb⟩
  · rintro ⟨hbox, hz, hzy, hyx, ht, hp⟩
    exact ⟨hbox, hz, hzy, hyx, ht, canBuild n x y z hn hz hzy hyx ht hp⟩

theorem actualCount (n : ℕ) : a n = closedCount n := by
  by_cases hn : n < 4
  · simpa [closedCount, hn] using fewRods hn
  · rw [largeTriangleCount (by omega : 4 ≤ n), triCard]
    simp [closedCount, hn]

end RodTriangle

theorem OMA.solution : type_of% @OMA.S_oeis_a160455.main := by
  simpa only [RodTriangle.actualCount] using RodTriangle.closedSeries
