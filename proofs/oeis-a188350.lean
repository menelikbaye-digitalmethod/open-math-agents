import OMAStatements.S_oeis_a188350

/-!
OEIS A188350 (R. H. Hardin): Number of arrangements of n+1 numbers x(i) in -1..1 with the sum of x(i)*x(i+1) equal to zero.
Conjectures from Mikhail Smirnov, Oct 15 2026: G.f.: (2/sqrt((1-3*x)*(1+x-4*x^2)) - 2 + 3*x)/(1-x). D-finite with recurrence n*a(n) - (3*n-1)*a(n-1) - (5*n-6)*a(n-2) + (19*n-25)*a(n-3) - 6*(2*n-3)*a(n-4) = 0 for n >= 5.

Proof. A word is its first letter followed by a shorter word, and the sum changes by the product of
the first two letters (`psum_cons`, `cnt_succ`). Changing every sign keeps the products and changing
every other sign negates them (`cnt_neg`, `cnt_alt`), so the counts f(n, s) of words starting with 0
and g(n, s) of words starting with 1 with sum s satisfy f(n+1, s) = f(n, s) + 2 g(n, s), g(n+1, s) =
g(n, s+1) + f(n, s) + g(n, s-1), g(n, -s) = g(n, s), and a(n) = f(n, 0) + 2 g(n, 0). The half-line
polynomials sum_(s >= 0) f(n, s) z^s and sum_(s >= 0) g(n, s) z^s obey a first-order system
(`polyI`, `polyII`); at the root z = X Y of the kernel z (1 - X - 2X^2) = X (1 - X)(1 + z^2) they
telescope (`ker_partial`, `kernel`), and with the two middle-column relations this gives G_0^2 (1 -
3X)(1 + X - 4X^2) = 1 for G_0 = sum_n g(n, 0) X^n (`hG0`, `KL`) and (1 - X) A = 1 + 2 G_0 for the
series A of the entry (`hA`). G_0 is the inverse of the square root of the block (`hGS`), which
gives the generating function (`gf`); G_0 satisfies a first-order equation in θ = X d/dX (`ode0`),
so the recurrence is the differential equation L A = B, an identity linear in G_0 (`ode`), read off
coefficientwise (`recur`). The argument (endpoint transfer, kernel, constant-term extraction) was
first written out in the-omega-institute/trureturing issue 24857 (31 Oct 2026); this is a Lean proof
along the same lines.
-/

namespace OMA.S_oeis_a188350

open Finset PowerSeries

/-! ### The operator θ = X d/dX on rational power series -/

/-- θ multiplies the n-th coefficient by n. -/
noncomputable def θ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

lemma coeff_θ (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = n * coeff n F := coeff_mk _ _

lemma θ_add (F G : ℚ⟦X⟧) : θ (F + G) = θ F + θ G := by
  ext n
  simp [coeff_θ, mul_add]

lemma θ_sub (F G : ℚ⟦X⟧) : θ (F - G) = θ F - θ G := by
  ext n
  simp [coeff_θ, mul_sub]

lemma θ_mul (F G : ℚ⟦X⟧) : θ (F * G) = θ F * G + F * θ G := by
  ext n
  simp only [coeff_θ, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

lemma θ_C (c : ℚ) : θ (C c) = 0 := by
  ext n
  rw [coeff_θ, coeff_C]
  split_ifs with h <;> simp [h]

lemma θ_one : θ 1 = 0 := by
  rw [← map_one C, θ_C]

lemma θ_ofNat (c : ℕ) [c.AtLeastTwo] : θ (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C c, θ_C]

lemma θ_X : θ X = X := by
  ext n
  rw [coeff_θ, coeff_X]
  split_ifs with h <;> simp [h]

lemma θ_X_pow (k : ℕ) : θ (X ^ k) = (k : ℚ⟦X⟧) * X ^ k := by
  ext n
  rw [coeff_θ, coeff_X_pow, ← map_natCast C, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]

lemma θ_neg (F : ℚ⟦X⟧) : θ (-F) = -θ F := by
  ext n
  simp [coeff_θ]

lemma θ_sq (F : ℚ⟦X⟧) : θ (F ^ 2) = 2 * F * θ F := by
  rw [pow_two, θ_mul]
  ring

/-- The coefficients of A * B up to K only see those of B up to K. -/
lemma coeff_mul_low (A B : ℚ⟦X⟧) (K : ℕ) (h : ∀ j ≤ K, coeff j B = 0) : coeff K (A * B) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.2 (by omega), mul_zero]

lemma coeff_X_pow_mul_low (W : ℚ⟦X⟧) (K : ℕ) : coeff K (X ^ (K + 1) * W) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma ne_zero_of_constantCoeff {G : ℚ⟦X⟧} (h : constantCoeff G ≠ 0) : G ≠ 0 := by
  intro hG
  rw [hG, map_zero] at h
  exact h rfl

lemma cc_ofNat (c : ℕ) [c.AtLeastTwo] :
    constantCoeff (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = OfNat.ofNat c := by
  rw [← map_ofNat C c, constantCoeff_C]

/-- The polynomial sum_i cs_i X^i. -/
noncomputable def pl (cs : List ℚ) : ℚ⟦X⟧ := ∑ i ∈ range cs.length, C (cs.getD i 0) * X ^ i

lemma coeff_pl_mul (cs : List ℚ) (G : ℚ⟦X⟧) (n : ℕ) (h : cs.length ≤ n + 1) :
    coeff n (pl cs * G) = ∑ i ∈ range cs.length, cs.getD i 0 * coeff (n - i) G := by
  unfold pl
  rw [sum_mul, map_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]

lemma coeff_pl_big (cs : List ℚ) (n : ℕ) (h : cs.length ≤ n) : coeff n (pl cs) = 0 := by
  unfold pl
  rw [map_sum]
  refine sum_eq_zero (fun i hi => ?_)
  rw [mem_range] at hi
  rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

/-! ### Words and the transfer recursion -/

/-- The words x(0), ..., x(n) over {-1, 0, 1}. -/
abbrev Wd (n : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)

/-- The adjacent-product sum x(0) x(1) + ... + x(n-1) x(n). -/
def psum {n : ℕ} (x : Fin (n + 1) → ℤ) : ℤ := ∑ i : Fin n, x i.castSucc * x i.succ

lemma a_eq_card (n : ℕ) : a n = ((Wd n).filter (fun x => psum x = 0)).card := rfl

lemma mem3 {v : ℤ} : v ∈ ({-1, 0, 1} : Finset ℤ) ↔ v = -1 ∨ v = 0 ∨ v = 1 := by
  simp

lemma psum_cons {n : ℕ} (v : ℤ) (y : Fin (n + 1) → ℤ) :
    psum (Fin.cons v y : Fin (n + 2) → ℤ) = v * y 0 + psum y := by
  unfold psum
  rw [Fin.sum_univ_succ]
  congr 1

/-- The words with first letter v and adjacent-product sum s. -/
def cnt (n : ℕ) (s v : ℤ) : ℕ := ((Wd n).filter (fun x => x 0 = v ∧ psum x = s)).card

lemma card_fiber (n : ℕ) (P : (Fin (n + 1) → ℤ) → Prop) [DecidablePred P] :
    ((Wd n).filter P).card =
      ∑ w ∈ ({-1, 0, 1} : Finset ℤ), ((Wd n).filter (fun x => x 0 = w ∧ P x)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := ({-1, 0, 1} : Finset ℤ))]
  · refine sum_congr rfl (fun w _ => ?_)
    rw [filter_filter, filter_congr (fun x _ => and_comm)]
  · intro x hx
    simp only [mem_coe, coe_filter, Set.mem_ofPred_eq, mem_filter, Fintype.mem_piFinset] at hx
    exact hx.1 0

lemma a_cnt (n : ℕ) : a n = cnt n 0 (-1) + cnt n 0 0 + cnt n 0 1 := by
  rw [a_eq_card, card_fiber, sum_insert (by simp), sum_insert (by simp), sum_singleton]
  simp only [cnt]
  ring

/-- Prepending the first letter. -/
lemma cnt_succ (n : ℕ) (s v : ℤ) (hv : v ∈ ({-1, 0, 1} : Finset ℤ)) :
    cnt (n + 1) s v = ∑ w ∈ ({-1, 0, 1} : Finset ℤ), cnt n (s - v * w) w := by
  have h1 : cnt (n + 1) s v = ((Wd n).filter (fun y => v * y 0 + psum y = s)).card := by
    unfold cnt
    refine card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons v y) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hx ⊢
      refine ⟨fun i => hx.1 i.succ, ?_⟩
      rw [← hx.2.2, ← Fin.cons_self_tail x, psum_cons, hx.2.1]
      simp [Fin.tail]
    · intro y hy
      simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hy ⊢
      refine ⟨fun i => ?_, by simp, by rw [psum_cons]; exact hy.2⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hv
      · simpa using hy.1 j
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      rw [← hx.2.1]
      exact Fin.cons_self_tail x
    · intro y _
      funext i
      simp [Fin.tail]
  rw [h1, card_fiber]
  refine sum_congr rfl (fun w _ => ?_)
  unfold cnt
  congr 1
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hy, h0, hs⟩
    exact ⟨hy, h0, by rw [← h0]; linarith⟩
  · rintro ⟨hy, h0, hs⟩
    exact ⟨hy, h0, by rw [h0]; linarith⟩

/-- The sign change of every letter keeps the products. -/
lemma cnt_neg (n : ℕ) (s v : ℤ) : cnt n s (-v) = cnt n s v := by
  unfold cnt
  refine card_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun i => ?_, by simp [hx.2.1], ?_⟩
    · have := hx.1 i
      simp only [mem3, Pi.neg_apply] at this ⊢
      omega
    · rw [← hx.2.2]
      simp [psum]
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun i => ?_, by simp [hx.2.1], ?_⟩
    · have := hx.1 i
      simp only [mem3, Pi.neg_apply] at this ⊢
      omega
    · rw [← hx.2.2]
      simp [psum]
  · intro x _
    simp
  · intro x _
    simp

/-- The sign change of every other letter negates the products. -/
def alt {n : ℕ} (x : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ := fun i => (-1) ^ (i : ℕ) * x i

lemma alt_alt {n : ℕ} (x : Fin (n + 1) → ℤ) : alt (alt x) = x := by
  funext i
  simp only [alt, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma psum_alt {n : ℕ} (x : Fin (n + 1) → ℤ) : psum (alt x) = -psum x := by
  unfold psum alt
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
  have h : ((-1 : ℤ) ^ (i : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  linear_combination (-(x i.castSucc * x i.succ)) * h

lemma cnt_alt (n : ℕ) (s v : ℤ) : cnt n (-s) v = cnt n s v := by
  unfold cnt
  refine card_nbij' alt alt ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun i => ?_, by simp [alt, hx.2.1], by rw [psum_alt, hx.2.2, neg_neg]⟩
    have := hx.1 i
    simp only [mem3, alt] at this ⊢
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> rw [h] <;> omega
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun i => ?_, by simp [alt, hx.2.1], by rw [psum_alt, hx.2.2]⟩
    have := hx.1 i
    simp only [mem3, alt] at this ⊢
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> rw [h] <;> omega
  · intro x _
    exact alt_alt x
  · intro x _
    exact alt_alt x

lemma psum_le {n : ℕ} (x : Fin (n + 1) → ℤ) (hx : x ∈ Wd n) : psum x ≤ n := by
  simp only [Fintype.mem_piFinset, mem3] at hx
  unfold psum
  calc ∑ i : Fin n, x i.castSucc * x i.succ ≤ ∑ _i : Fin n, (1 : ℤ) := by
        refine sum_le_sum (fun i _ => ?_)
        rcases hx i.castSucc with h | h | h <;> rcases hx i.succ with h' | h' | h' <;>
          rw [h, h'] <;> norm_num
    _ = n := by simp

lemma cnt_big (n : ℕ) (s v : ℤ) (h : (n : ℤ) < s) : cnt n s v = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx ⟨_, hs⟩
  have := psum_le x hx
  omega

/-- f(n, s): words ending... starting with 0; g(n, s): words starting with 1 (and, by the sign
change, with -1). -/
def fc (n : ℕ) (s : ℤ) : ℕ := cnt n s 0

def gc (n : ℕ) (s : ℤ) : ℕ := cnt n s 1

lemma fc_succ (n : ℕ) (s : ℤ) : fc (n + 1) s = fc n s + 2 * gc n s := by
  unfold fc gc
  rw [cnt_succ n s 0 (by simp)]
  rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
  simp only [zero_mul, sub_zero]
  rw [show cnt n s (-1) = cnt n s 1 from cnt_neg n s 1]
  ring

lemma gc_succ (n : ℕ) (s : ℤ) : gc (n + 1) s = gc n (s + 1) + fc n s + gc n (s - 1) := by
  unfold fc gc
  rw [cnt_succ n s 1 (by simp)]
  rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
  simp only [one_mul, mul_zero, sub_zero, sub_neg_eq_add, one_mul]
  rw [show cnt n (s + 1) (-1) = cnt n (s + 1) 1 from cnt_neg n (s + 1) 1]
  ring

lemma gc_neg (n : ℕ) (s : ℤ) : gc n (-s) = gc n s := cnt_alt n s 1

/-! ### The half-line polynomials -/

/-- Phi_n(z) = sum_(s >= 0) f(n, s) z^s and Gamma_n(z) = sum_(s >= 0) g(n, s) z^s. -/
noncomputable def Φp (n : ℕ) : Polynomial ℚ :=
  ∑ s ∈ range (n + 1), Polynomial.C (fc n s : ℚ) * Polynomial.X ^ s

noncomputable def Γp (n : ℕ) : Polynomial ℚ :=
  ∑ s ∈ range (n + 1), Polynomial.C (gc n s : ℚ) * Polynomial.X ^ s

lemma coeff_Φp (n s : ℕ) : (Φp n).coeff s = (fc n s : ℚ) := by
  unfold Φp
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [show fc n s = 0 from cnt_big n s 0 (by omega)]
    simp

lemma coeff_Γp (n s : ℕ) : (Γp n).coeff s = (gc n s : ℚ) := by
  unfold Γp
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [show gc n s = 0 from cnt_big n s 1 (by omega)]
    simp

/-- Starting with 0: append nothing to the sum. -/
lemma polyI (n : ℕ) : Φp (n + 1) = Φp n + Γp n + Γp n := by
  ext s
  rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_Φp, coeff_Φp, coeff_Γp, fc_succ]
  push_cast
  ring

/-- Starting with 1: the sum moves by -1, 0 or +1, folded at 0 by the symmetry s -> -s. -/
lemma polyII (n : ℕ) :
    Polynomial.X * Γp (n + 1) = Polynomial.X * Φp n + (Polynomial.X ^ 2 + 1) * Γp n +
      Polynomial.C (gc n 1 : ℚ) * Polynomial.X - Polynomial.C (gc n 0 : ℚ) := by
  ext s
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add, add_mul, one_mul,
    Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_X_pow_mul']
  rcases s with _ | t
  · simp [coeff_Γp]
  · simp only [Polynomial.coeff_X_mul, coeff_Γp, coeff_Φp, if_neg (show t + 1 ≠ 0 by omega)]
    rw [gc_succ]
    rcases t with _ | t
    · simp only [if_neg (show ¬ 2 ≤ 0 + 1 by omega), if_pos (show (0 + 1 : ℕ) = 1 by rfl)]
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, gc_neg]
      push_cast
      ring
    · rw [if_pos (show 2 ≤ t + 1 + 1 by omega), if_neg (show t + 1 + 1 ≠ 1 by omega),
        show t + 1 + 1 - 2 = t by omega]
      push_cast
      rw [show ((t : ℤ) + 1 - 1) = (t : ℤ) by ring]
      ring

/-! ### The kernel root -/

/-- y(n+1) = y(n) - [n = 0] + 2 y(n-1) + (y^2)(n-1) - (y^2)(n-2). -/
def yz : ℕ → ℚ
  | 0 => 1
  | n + 1 => yz n - (if n = 0 then 1 else 0) + (if n = 0 then 0 else 2 * yz (n - 1)) +
      ∑ k : Fin n, yz k * yz (n - 1 - k) - ∑ k : Fin (n - 1), yz k * yz (n - 2 - k)

/-- Y = 1 - X + X Y + 2 X^2 Y + X^2 Y^2 - X^3 Y^2, so that Z = X Y is the small root of the kernel
z (1 - X - 2X^2) = X (1 - X)(1 + z^2). -/
noncomputable def Y : ℚ⟦X⟧ := PowerSeries.mk yz

lemma yz_succ (n : ℕ) (hn : 1 ≤ n) : yz (n + 1) = yz n + 2 * yz (n - 1) +
    ∑ k ∈ range n, yz k * yz (n - 1 - k) - ∑ k ∈ range (n - 1), yz k * yz (n - 2 - k) := by
  rw [yz, if_neg (by omega), if_neg (by omega),
    Fin.sum_univ_eq_sum_range (fun k => yz k * yz (n - 1 - k)) n,
    Fin.sum_univ_eq_sum_range (fun k => yz k * yz (n - 2 - k)) (n - 1)]
  ring

lemma coeff_Ysq (m : ℕ) : coeff m (Y ^ 2) = ∑ k ∈ range (m + 1), yz k * yz (m - k) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Y]

lemma Y_quad : Y = 1 - X + X * Y + X ^ 2 * (Y + Y) + X ^ 2 * Y ^ 2 - X ^ 3 * Y ^ 2 := by
  ext n
  rw [map_sub, map_add, map_add, map_add, map_sub]
  rcases n with _ | _ | m
  · simp [Y, yz]
  · simp [Y, yz, coeff_X_pow_mul', coeff_one, coeff_X]
  · rw [coeff_one, if_neg (show m + 1 + 1 ≠ 0 by omega), coeff_X,
      if_neg (show m + 1 + 1 ≠ 1 by omega), coeff_succ_X_mul, coeff_X_pow_mul',
      if_pos (show 2 ≤ m + 1 + 1 by omega), coeff_X_pow_mul', if_pos (show 2 ≤ m + 1 + 1 by omega),
      coeff_X_pow_mul', show m + 1 + 1 - 2 = m by omega, map_add, coeff_Ysq, coeff_Ysq]
    simp only [Y, coeff_mk]
    rw [yz_succ (m + 1) (by omega), show m + 1 - 1 = m by omega]
    split_ifs with h3
    · rw [show m + 1 + 1 - 3 = m - 1 by omega, show m - 1 + 1 = m by omega,
        show m + 1 - 2 = m - 1 by omega]
      ring
    · obtain rfl : m = 0 := by omega
      simp
      ring

noncomputable def Z : ℚ⟦X⟧ := X * Y

lemma kerZ : Z * (1 - X - 2 * X ^ 2) = X * (1 - X) * (1 + Z ^ 2) := by
  unfold Z
  linear_combination X * Y_quad

lemma Z_ne : Z ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [Z, coeff_succ_X_mul, map_zero] at h1
  simp [Y, yz] at h1

/-! ### The kernel identity -/

noncomputable def e (n : ℕ) : ℚ⟦X⟧ := Polynomial.aeval Z (Φp n)

noncomputable def h (n : ℕ) : ℚ⟦X⟧ := Polynomial.aeval Z (Γp n)

lemma eh_I (n : ℕ) : e (n + 1) = e n + h n + h n := by
  unfold e h
  rw [polyI, map_add, map_add]

lemma eh_II (n : ℕ) :
    Z * h (n + 1) = Z * e n + (Z ^ 2 + 1) * h n + (gc n 1 : ℚ⟦X⟧) * Z - (gc n 0 : ℚ⟦X⟧) := by
  have hh := congrArg (Polynomial.aeval Z) (polyII n)
  simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, map_natCast,
    Polynomial.aeval_C] at hh
  unfold e h
  linear_combination hh

lemma e_zero : e 0 = 1 := by
  have h0 : fc 0 0 = 1 := by decide
  simp [e, Φp, h0]

lemma h_zero : h 0 = 1 := by
  have h0 : gc 0 0 = 1 := by decide
  simp [h, Γp, h0]

lemma ker_partial (N : ℕ) :
    Z + X * (1 - X) * (Z * (∑ n ∈ range N, X ^ n * (gc n 1 : ℚ⟦X⟧)) -
      ∑ n ∈ range N, X ^ n * (gc n 0 : ℚ⟦X⟧)) =
      X ^ N * (X * Z * e N + (1 - X) * Z * h N) := by
  induction N with
  | zero =>
    simp [e_zero, h_zero]
    ring
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih - X ^ (N + 2) * Z * eh_I N - X ^ (N + 1) * (1 - X) * eh_II N +
      X ^ N * h N * kerZ

/-- The series of the middle columns: F_0 = sum_n f(n, 0) X^n, G_s = sum_n g(n, s) X^n. -/
noncomputable def F0 : ℚ⟦X⟧ := PowerSeries.mk fun n => (fc n 0 : ℚ)

noncomputable def Gs (s : ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (gc n s : ℚ)

lemma trunc_G (s : ℤ) (N j : ℕ) (hj : j < N) :
    coeff j (∑ n ∈ range N, X ^ n * ((gc n s : ℕ) : ℚ⟦X⟧)) = coeff j (Gs s) := by
  rw [map_sum, sum_eq_single j]
  · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← map_natCast C, coeff_zero_C]
    simp [Gs]
  · intro m _ hm
    rw [coeff_X_pow_mul']
    split_ifs with hh
    · rw [← map_natCast C, coeff_C, if_neg (by omega)]
    · rfl
  · intro hh
    rw [mem_range] at hh
    omega

lemma kernel : Z + X * (1 - X) * (Z * Gs 1 - Gs 0) = 0 := by
  ext K
  have hk := congrArg (coeff K) (ker_partial (K + 1))
  rw [coeff_X_pow_mul_low] at hk
  have d : coeff K (X * (1 - X) * (Z * (∑ n ∈ range (K + 1), X ^ n * ((gc n 1 : ℕ) : ℚ⟦X⟧)) -
      ∑ n ∈ range (K + 1), X ^ n * ((gc n 0 : ℕ) : ℚ⟦X⟧)) - X * (1 - X) * (Z * Gs 1 - Gs 0)) = 0 := by
    rw [← mul_sub]
    apply coeff_mul_low
    intro j hj
    rw [map_sub, map_sub, map_sub]
    have e1 : coeff j (Z * (∑ n ∈ range (K + 1), X ^ n * ((gc n 1 : ℕ) : ℚ⟦X⟧)) - Z * Gs 1) = 0 := by
      rw [← mul_sub]
      apply coeff_mul_low
      intro i hi
      rw [map_sub, trunc_G 1 (K + 1) i (by omega), sub_self]
    rw [map_sub] at e1
    rw [trunc_G 0 (K + 1) j (by omega)]
    linarith
  rw [map_add] at hk
  rw [map_sub] at d
  rw [map_add, map_zero]
  linarith

lemma F0_edge : F0 = 1 + X * (F0 + Gs 0 + Gs 0) := by
  ext n
  rcases n with _ | m
  · have : fc 0 0 = 1 := by decide
    simp [F0, this]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add]
    simp only [F0, Gs, map_add, coeff_mk]
    rw [fc_succ]
    push_cast
    ring

lemma G0_edge : Gs 0 = 1 + X * (F0 + Gs 1 + Gs 1) := by
  ext n
  rcases n with _ | m
  · have : gc 0 0 = 1 := by decide
    simp [Gs, this]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add]
    simp only [F0, Gs, map_add, coeff_mk]
    rw [gc_succ, show (0 : ℤ) - 1 = -1 by norm_num, gc_neg, zero_add]
    push_cast
    ring

/-- The middle column from the kernel identity: G_0 (2X(1 - X) - (1 - X - 2X^2) Z) = Z. -/
lemma hG0 : Gs 0 * (2 * X * (1 - X) - (1 - X - 2 * X ^ 2) * Z) = Z := by
  linear_combination (-2 : ℚ⟦X⟧) * kernel - X * Z * F0_edge - (1 - X) * Z * G0_edge

/-- G_0 = 1/sqrt((1 - 3X)(1 + X - 4X^2)): G_0^2 (1 - 2X - 7X^2 + 12X^3) = 1. -/
lemma KL : Gs 0 ^ 2 * (1 - 2 * X - 7 * X ^ 2 + 12 * X ^ 3) = 1 := by
  have hD : (2 * X * (1 - X) - (1 - X - 2 * X ^ 2) * Z) ^ 2 =
      (1 - 2 * X - 7 * X ^ 2 + 12 * X ^ 3) * Z ^ 2 := by
    linear_combination (-4 * X * (1 - X)) * kerZ
  apply mul_right_cancel₀ (pow_ne_zero 2 Z_ne)
  linear_combination (-Gs 0 ^ 2) * hD + (Gs 0 * (2 * X * (1 - X) - (1 - X - 2 * X ^ 2) * Z) + Z) * hG0

/-! ### The generating function of the words -/

lemma a_fg (n : ℕ) : (a n : ℚ) = fc n 0 + 2 * gc n 0 := by
  rw [a_cnt, show cnt n 0 (-1) = cnt n 0 1 from cnt_neg n 0 1]
  unfold fc gc
  push_cast
  ring

/-- The series of the entry, a(0) = 3 included. -/
noncomputable def Aser : ℚ⟦X⟧ := PowerSeries.mk fun n => (a n : ℚ)

lemma hA : (1 - X) * Aser = 1 + 2 * Gs 0 := by
  have h1 : Aser = F0 + Gs 0 + Gs 0 := by
    ext n
    simp only [Aser, F0, Gs, map_add, coeff_mk]
    rw [a_fg]
    ring
  rw [h1]
  linear_combination F0_edge

/-- G_0 satisfies a first-order equation, from G_0^2 R = 1. -/
lemma ode0 : (2 - 4 * X - 14 * X ^ 2 + 24 * X ^ 3) * θ (Gs 0) = (2 * X + 14 * X ^ 2 - 36 * X ^ 3) * Gs 0 := by
  have h := congrArg θ KL
  simp only [θ_add, θ_sub, θ_mul, θ_sq, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg, Nat.cast_ofNat] at h
  linear_combination (Gs 0 * (1 - 2 * X - 7 * X ^ 2 + 12 * X ^ 3)) * h - (2 * (1 - 2 * X - 7 * X ^ 2 + 12 * X ^ 3) * θ (Gs 0) + Gs 0 * (-2 * X - 14 * X ^ 2 + 36 * X ^ 3)) * KL

/-- Smirnov's recurrence as a differential equation: L A = B. -/
lemma ode : pl [1, -3, -5, 19, -12] * θ Aser + pl [0, -2, -4, 32, -30] * Aser = pl [0, -1, -7, 18] := by
  have e1 : (1 - X) * Aser = (1) + (2) * Gs 0 := hA
  have e2 : (-X) * Aser + (1 - X) * θ Aser = 0 + 0 * Gs 0 + (2) * θ (Gs 0) := by
    have h := congrArg θ e1
    simp only [θ_add, θ_sub, θ_mul, θ_sq, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg, Nat.cast_ofNat] at h
    linear_combination h
  have o1 := ode0
  have hK : ((1) : ℚ⟦X⟧) ≠ 0 := ne_zero_of_constantCoeff (by simp [cc_ofNat])
  have h : (1) * ((1 - 3 * X - 5 * X ^ 2 + 19 * X ^ 3 - 12 * X ^ 4) * θ Aser + (-2 * X - 4 * X ^ 2 + 32 * X ^ 3 - 30 * X ^ 4) * Aser) = (1) * (-X - 7 * X ^ 2 + 18 * X ^ 3) := by
    linear_combination (-X - 7 * X ^ 2 + 18 * X ^ 3) * e1 + (1 - 2 * X - 7 * X ^ 2 + 12 * X ^ 3) * e2 + (1) * o1
  have ha1 : pl [1, -3, -5, 19, -12] = (1 - 3 * X - 5 * X ^ 2 + 19 * X ^ 3 - 12 * X ^ 4) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have ha0 : pl [0, -2, -4, 32, -30] = (-2 * X - 4 * X ^ 2 + 32 * X ^ 3 - 30 * X ^ 4) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have hB : pl [0, -1, -7, 18] = (-X - 7 * X ^ 2 + 18 * X ^ 3) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  rw [ha1, ha0, hB]
  exact mul_left_cancel₀ hK h

/-- Smirnov's recurrence. -/
theorem recur : ∀ n : ℕ, 5 ≤ n →
    (n : ℤ) * (a n : ℤ) - (3 * (n : ℤ) - 1) * (a (n - 1) : ℤ) - (5 * (n : ℤ) - 6) * (a (n - 2) : ℤ) + (19 * (n : ℤ) - 25) * (a (n - 3) : ℤ) - 6 * (2 * (n : ℤ) - 3) * (a (n - 4) : ℤ) = 0 := by
  intro n hn
  have h := congrArg (coeff n) ode
  rw [map_add, coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_mul _ _ _ (by norm_num; omega),
    coeff_pl_big _ _ (by norm_num; omega)] at h
  simp only [coeff_θ, Aser, coeff_mk, sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero,
    List.getD_cons_succ, List.length_cons, List.length_nil, Nat.sub_zero] at h
  have c1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [c1, c2, c3, c4] at h
  have goal : (n : ℚ) * (a n : ℚ) - (3 * (n : ℚ) - 1) * (a (n - 1) : ℚ) - (5 * (n : ℚ) - 6) * (a (n - 2) : ℚ) + (19 * (n : ℚ) - 25) * (a (n - 3) : ℚ) - 6 * (2 * (n : ℚ) - 3) * (a (n - 4) : ℚ) = 0 := by
    linear_combination h
  exact_mod_cast goal

/-! ### The square root -/

lemma rad_const : constantCoeff ((1 - 3 * X) * (1 + X - 4 * X ^ 2) - 1 : PowerSeries ℚ) = 0 := by
  simp

lemma S_sq : S ^ 2 = (1 - 3 * X) * (1 + X - 4 * X ^ 2) := by
  have ha : HasSubst ((1 - 3 * X) * (1 + X - 4 * X ^ 2) - 1 : PowerSeries ℚ) :=
    HasSubst.of_constantCoeff_zero' rad_const
  rw [S, ← subst_pow ha, pow_two (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)),
    ← PowerSeries.binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, PowerSeries.binomialSeries_nat, pow_one,
    ← coe_substAlgHom ha, map_add, map_one, coe_substAlgHom ha, subst_X ha]
  ring

lemma S_const : constantCoeff S = 1 := by
  have ha := HasSubst.of_constantCoeff_zero' rad_const
  have h := constantCoeff_subst ha (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  rw [finsum_eq_single _ 0] at h
  · refine h.trans ?_
    simp
  · intro d hd
    have h0 : MvPowerSeries.constantCoeff
        ((1 - 3 * X) * (1 + X - 4 * X ^ 2) - 1 : PowerSeries ℚ) = 0 := rad_const
    rw [map_pow, h0, zero_pow hd, smul_zero]

lemma G0_const : constantCoeff (Gs 0) = 1 := by
  have : gc 0 0 = 1 := by decide
  simp [Gs, ← coeff_zero_eq_constantCoeff_apply, this]

/-- G_0 is the inverse of the square root. -/
lemma hGS : Gs 0 * S = 1 := by
  have h1 : (Gs 0 * S - 1) * (Gs 0 * S + 1) = 0 := by
    linear_combination Gs 0 ^ 2 * S_sq + KL
  rcases mul_eq_zero.mp h1 with hh | hh
  · exact sub_eq_zero.mp hh
  · exfalso
    have := congrArg constantCoeff hh
    rw [map_add, map_mul, S_const, G0_const] at this
    norm_num at this

/-- Smirnov's generating function. -/
lemma gf : PowerSeries.mk (fun n => if 1 ≤ n then (a n : ℚ) else 0) =
    (2 * S⁻¹ - 2 + 3 * X) * (1 - X : PowerSeries ℚ)⁻¹ := by
  have a0 : a 0 = 3 := by decide
  have hm : PowerSeries.mk (fun n => if 1 ≤ n then (a n : ℚ) else 0) = Aser - 3 := by
    ext n
    rcases n with _ | n
    · simp [Aser, a0, cc_ofNat]
    · rw [map_sub, show (3 : ℚ⟦X⟧) = C 3 from (map_ofNat C 3).symm, coeff_C, if_neg (by omega)]
      simp [Aser]
  have hinv : (1 - X : ℚ⟦X⟧) * (1 - X : ℚ⟦X⟧)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hS : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [S_const]; norm_num)
  rw [hm]
  linear_combination (1 - X : ℚ⟦X⟧)⁻¹ * hA + (-2 * (1 - X : ℚ⟦X⟧)⁻¹ * Gs 0) * hS +
    (2 * (1 - X : ℚ⟦X⟧)⁻¹ * S⁻¹) * hGS - (Aser - 3) * hinv

/-- Smirnov's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if 1 ≤ n then (a n : ℚ) else 0) =
        (2 * S⁻¹ - 2 + 3 * X) * (1 - X : PowerSeries ℚ)⁻¹ ∧
    ∀ n : ℕ, 5 ≤ n →
      (n : ℤ) * (a n : ℤ) - (3 * (n : ℤ) - 1) * (a (n - 1) : ℤ) - (5 * (n : ℤ) - 6) * (a (n - 2) : ℤ) +
        (19 * (n : ℤ) - 25) * (a (n - 3) : ℤ) - 6 * (2 * (n : ℤ) - 3) * (a (n - 4) : ℤ) = 0 :=
  ⟨gf, recur⟩

end OMA.S_oeis_a188350

theorem OMA.solution : type_of% @OMA.S_oeis_a188350.main :=
  OMA.S_oeis_a188350.conjecture
