import OMAStatements.S_oeis_a308824
import Mathlib

namespace OMA.S_oeis_a308824

open PowerSeries in
section
end

def nest : ℕ → ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | 0, N, _, w => if N = 0 then w [] else 0
  | m+1, N, c, w => ∑ x ∈ Finset.Icc c (N / (m+1)), nest m (N - x) x (fun l => w (x :: l))

lemma nest_zero (N c : ℕ) (w : List ℕ → ℤ) : nest 0 N c w = if N = 0 then w [] else 0 := rfl
lemma nest_succ (m N c : ℕ) (w : List ℕ → ℤ) :
    nest (m+1) N c w = ∑ x ∈ Finset.Icc c (N / (m+1)), nest m (N - x) x (fun l => w (x :: l)) := rfl

lemma nest_cong : ∀ (m N c : ℕ) (w w' : List ℕ → ℤ),
    (∀ l : List ℕ, l.length = m → l.sum = N → (∀ x ∈ l, c ≤ x) → w l = w' l) →
    nest m N c w = nest m N c w'
  | 0, N, c, w, w', h => by
    unfold nest
    by_cases hN : N = 0
    · simp only [hN, if_true]; exact h [] rfl (by simp [hN]) (by simp)
    · simp [hN]
  | m+1, N, c, w, w', h => by
    unfold nest
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_Icc] at hx
    apply nest_cong
    intro l hl hs hge
    apply h
    · simp [hl]
    · have : x ≤ N := le_trans hx.2 (Nat.div_le_self _ _)
      simp [hs]; omega
    · intro y hy
      simp at hy
      rcases hy with rfl | hy
      · exact hx.1
      · exact le_trans hx.1 (hge y hy)

lemma nest_add : ∀ (m N c : ℕ) (w w' : List ℕ → ℤ),
    nest m N c (fun l => w l + w' l) = nest m N c w + nest m N c w'
  | 0, N, c, w, w' => by unfold nest; split_ifs <;> simp
  | m+1, N, c, w, w' => by
    unfold nest
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact nest_add m _ _ _ _

lemma nest_smul : ∀ (m N c : ℕ) (r : ℤ) (w : List ℕ → ℤ),
    nest m N c (fun l => r * w l) = r * nest m N c w
  | 0, N, c, r, w => by unfold nest; split_ifs <;> simp
  | m+1, N, c, r, w => by
    unfold nest
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact nest_smul m _ _ _ _

lemma nest_sub (m N c : ℕ) (w w' : List ℕ → ℤ) :
    nest m N c (fun l => w l - w' l) = nest m N c w - nest m N c w' := by
  have e : (fun l => w l - w' l) = fun l => w l + (-1) * w' l := by funext l; ring
  rw [e, nest_add, nest_smul]; ring

lemma nest_vanish : ∀ (m N c : ℕ) (w : List ℕ → ℤ), 1 ≤ c → N < m → nest m N c w = 0
  | 0, N, c, w, _, h => by omega
  | m+1, N, c, w, hc, h => by
    unfold nest
    have : N / (m+1) = 0 := Nat.div_eq_of_lt h
    rw [this]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_Icc] at hx
    omega

lemma nest_split (m N c : ℕ) (w : List ℕ → ℤ) :
    nest (m+1) N c w = nest (m+1) N (c+1) w +
      (if c ≤ N / (m+1) then nest m (N - c) c (fun l => w (c :: l)) else 0) := by
  by_cases h : c ≤ N / (m+1)
  · have e : Finset.Icc c (N / (m+1)) = insert c (Finset.Icc (c+1) (N / (m+1))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [nest_succ, nest_succ m N (c+1), e, Finset.sum_insert (by simp)]
    simp only [h, if_true]; ring
  · have e1 : Finset.Icc c (N / (m+1)) = ∅ := by ext x; simp; omega
    have e2 : Finset.Icc (c+1) (N / (m+1)) = ∅ := by ext x; simp; omega
    rw [nest_succ, nest_succ m N (c+1), e1, e2]; simp [h]

lemma sum_Icc_shift (c b : ℕ) (hb : 1 ≤ b) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.Icc (c+1) b, f x = ∑ y ∈ Finset.Icc c (b-1), f (y+1) := by
  apply Finset.sum_nbij' (fun x => x - 1) (fun y => y + 1)
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; omega
  · intro y hy; simp
  · intro x hx; simp only [Finset.mem_Icc] at hx; congr 1; omega

lemma nest_shift : ∀ (m N c : ℕ) (w : List ℕ → ℤ),
    nest (m+1) N (c+1) w =
      (if m+1 ≤ N then nest (m+1) (N - (m+1)) c (fun l => w (l.map Nat.succ)) else 0)
  | m, N, c, w => by
    by_cases hN : m + 1 ≤ N
    · simp only [hN, if_true]
      have hb : 1 ≤ N / (m+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have hb2 : (N - (m+1)) / (m+1) = N / (m+1) - 1 := by
        have : N = (N - (m+1)) + (m+1) := by omega
        conv_rhs => rw [this]
        rw [Nat.add_div_right _ (by omega)]; simp
      rw [nest_succ, nest_succ, sum_Icc_shift _ _ hb, hb2]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_Icc] at hy
      have hy2 : (y+1) * (m+1) ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 (by omega)
      cases m with
      | zero =>
        simp only [nest_zero]
        have : N - (y+1) = 0 ↔ N - 1 - y = 0 := by omega
        simp only [this]
        simp
      | succ m' =>
        rw [nest_shift m' (N - (y+1)) y]
        have h0 : y + 1 + (m'+1) ≤ N := by nlinarith
        have h1 : m' + 1 ≤ N - (y+1) := by omega
        simp only [h1, if_true]
        have e : N - (y+1) - (m'+1) = N - (m'+1+1) - y := by omega
        rw [e]
        apply nest_cong
        intro l _ _ _
        simp
    · have : N / (m+1) = 0 := Nat.div_eq_of_lt (by omega)
      simp only [hN, if_false]
      rw [nest_succ, this]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_Icc] at hx
      omega

lemma nest_step (m N : ℕ) (w : List ℕ → ℤ) :
    nest (m+1) N 1 w = if m+1 ≤ N then
      nest (m+1) (N - (m+1)) 1 (fun l => w (l.map Nat.succ)) + nest m (N - 1) 1 (fun l => w (1 :: l))
      else 0 := by
  rw [nest_split, nest_shift]
  by_cases h : m + 1 ≤ N
  · have h2 : 1 ≤ N / (m+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    simp [h, h2]
  · have h2 : ¬ 1 ≤ N / (m+1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    simp [h, h2]

lemma nest_one (N c : ℕ) (w : List ℕ → ℤ) : nest 1 N c w = if c ≤ N then w [N] else 0 := by
  rw [nest_succ]
  simp only [Nat.div_one, nest_zero]
  by_cases h : c ≤ N
  · rw [Finset.sum_eq_single N]
    · simp [h]
    · intro b hb hne
      have : N - b ≠ 0 := by simp at hb; omega
      simp [this]
    · intro hN; simp at hN; omega
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro x hx
      simp at hx; omega

lemma nest_succ2 (m N c : ℕ) (w : List ℕ → ℤ) :
    nest (m+2) N c w = ∑ x ∈ Finset.Icc c (N / (m+2)), nest (m+1) (N - x) x (fun l => w (x :: l)) := rfl

lemma nest_const (m N c : ℕ) (r : ℤ) : nest m N c (fun _ => r) = r * nest m N c (fun _ => 1) := by
  have := nest_smul m N c r (fun _ => 1)
  simpa using this

def wO (l : List ℕ) : ℤ := (l.map (fun x => ((x % 2 : ℕ) : ℤ))).sum
def wMin (l : List ℕ) : ℤ := ((l.headD 0 : ℕ) : ℤ)
def wK (l : List ℕ) : ℤ := ((l.getD 1 0 : ℕ) : ℤ)
def wKO (l : List ℕ) : ℤ := (((l.getD 1 0) % 2 : ℕ) : ℤ)
def wSO (l : List ℕ) : ℤ := (((l.headD 0) % 2 : ℕ) : ℤ)
def wT (l : List ℕ) : ℤ := ((l.sum : ℕ) : ℤ)

def sP (m N : ℕ) : ℤ := nest m N 1 (fun _ => 1)
def sO (m N : ℕ) : ℤ := nest m N 1 wO
def sS (m N : ℕ) : ℤ := nest m N 1 wMin
def sK (m N : ℕ) : ℤ := nest m N 1 wK
def sKO (m N : ℕ) : ℤ := nest m N 1 wKO
def sSO (m N : ℕ) : ℤ := nest m N 1 wSO
def sT (m N : ℕ) : ℤ := nest m N 1 wT

lemma sP_vanish (m N : ℕ) (h : N < m) : sP m N = 0 := nest_vanish m N 1 _ le_rfl h
lemma sS_vanish (m N : ℕ) (h : N < m) : sS m N = 0 := nest_vanish m N 1 _ le_rfl h

lemma wO_map_succ (l : List ℕ) : wO (l.map Nat.succ) = (l.length : ℤ) - wO l := by
  induction l with
  | nil => simp [wO]
  | cons x l ih =>
    simp only [wO, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    have : ((Nat.succ x % 2 : ℕ) : ℤ) = 1 - ((x % 2 : ℕ) : ℤ) := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
      · simp [Nat.succ_eq_add_one, Nat.add_mod, h]
    rw [this]; push_cast; ring

lemma wT_map_succ (l : List ℕ) : wT (l.map Nat.succ) = wT l + (l.length : ℤ) := by
  induction l with
  | nil => simp [wT]
  | cons x l ih =>
    simp only [wT, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]; ring

lemma wO_cons (x : ℕ) (l : List ℕ) : wO (x :: l) = ((x % 2 : ℕ) : ℤ) + wO l := by
  simp [wO]

lemma sP_succ (m N : ℕ) : sP (m+1) N =
    if m+1 ≤ N then sP (m+1) (N-(m+1)) + sP m (N-1) else 0 := by
  unfold sP; rw [nest_step]

lemma sS_succ (m N : ℕ) : sS (m+1) N =
    if m+1 ≤ N then sS (m+1) (N-(m+1)) + sP (m+1) (N-(m+1)) + sP m (N-1) else 0 := by
  unfold sS; rw [nest_step]
  split_ifs with h
  · have e1 : nest (m+1) (N-(m+1)) 1 (fun l => wMin (l.map Nat.succ)) =
        nest (m+1) (N-(m+1)) 1 (fun l => wMin l + 1) := by
      apply nest_cong; intro l hl _ _
      cases l with
      | nil => simp at hl
      | cons x l => simp [wMin]
    have e2 : nest m (N-1) 1 (fun l => wMin (1 :: l)) = nest m (N-1) 1 (fun _ => 1) := by
      apply nest_cong; intro l _ _ _
      simp [wMin]
    rw [e1, e2, nest_add]
    unfold sP; ring
  · rfl

lemma sK_succ (m N : ℕ) : sK (m+2) N =
    if m+2 ≤ N then sK (m+2) (N-(m+2)) + sP (m+2) (N-(m+2)) + sS (m+1) (N-1) else 0 := by
  unfold sK; rw [nest_step]
  split_ifs with h
  · have e1 : nest (m+2) (N-(m+2)) 1 (fun l => wK (l.map Nat.succ)) =
        nest (m+2) (N-(m+2)) 1 (fun l => wK l + 1) := by
      apply nest_cong; intro l hl _ _
      match l, hl with
      | x :: y :: l, _ => simp [wK]
    have e2 : nest (m+1) (N-1) 1 (fun l => wK (1 :: l)) = nest (m+1) (N-1) 1 wMin := by
      apply nest_cong; intro l _ _ _
      cases l <;> simp [wK, wMin]
    rw [e1, e2, nest_add]
    unfold sP sS; ring
  · rfl

open PowerSeries

lemma ps_step (F H G : ℕ → ℤ) (m : ℕ) (hG : ∀ N, N < m → G N = 0)
    (h : ∀ N, F N = if m+1 ≤ N then H (N-(m+1)) + G (N-1) else 0) :
    mk F = X^(m+1) * mk H + X * mk G := by
  ext N
  rw [coeff_mk, map_add, coeff_X_pow_mul', coeff_mk, h N]
  rcases N with _ | N
  · simp
  · rw [coeff_succ_X_mul, coeff_mk]
    by_cases hN : m + 1 ≤ N + 1
    · simp [hN]
    · simp only [hN, if_false, zero_add]
      rw [hG N (by omega)]

lemma mk_add (u v : ℕ → ℤ) : mk (fun n => u n + v n) = mk u + mk v := by
  ext n; simp [coeff_mk]

lemma coeff_zmul (c : ℤ) (φ : ℤ⟦X⟧) (n : ℕ) : coeff n ((c : ℤ⟦X⟧) * φ) = c * coeff n φ := by
  rw [← map_intCast (C : ℤ →+* ℤ⟦X⟧) c, coeff_C_mul]; simp

lemma mk_zmul (c : ℤ) (u : ℕ → ℤ) : mk (fun n => c * u n) = (c : ℤ⟦X⟧) * mk u := by
  ext n; rw [coeff_zmul]; simp [coeff_mk]

lemma ps_ne_zero (D : ℤ⟦X⟧) (h : constantCoeff D = 1) : D ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

lemma mkP0 : mk (sP 0) = 1 := by
  ext n; simp only [coeff_mk, sP, nest_zero, coeff_one]

lemma mkZ0 (w : List ℕ → ℤ) (hw : w [] = 0) : mk (fun N => nest 0 N 1 w) = 0 := by
  ext n; simp only [coeff_mk, nest_zero, map_zero]
  by_cases h : n = 0 <;> simp [h, hw]

lemma rel_K5 : mk (sK 5) = X^5 * (((1:ℤ):ℤ⟦X⟧) * mk (sK 5) + ((1:ℤ):ℤ⟦X⟧) * mk (sP 5)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sS 4)) := by
  have h := ps_step (sK 5) (fun N => (1:ℤ) * sK 5 N + (1:ℤ) * sP 5 N) (fun N => (1:ℤ) * sS 4 N) 4
    (fun N hN => by simp only [sS_vanish 4 N hN, mul_zero, add_zero])
    (fun N => by rw [sK_succ 3 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_P1 : mk (sP 1) = X^1 * (((1:ℤ):ℤ⟦X⟧) * mk (sP 1)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 0)) := by
  have h := ps_step (sP 1) (fun N => (1:ℤ) * sP 1 N) (fun N => (1:ℤ) * sP 0 N) 0
    (fun N hN => by simp only [sP_vanish 0 N hN, mul_zero, add_zero])
    (fun N => by rw [sP_succ 0 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_P2 : mk (sP 2) = X^2 * (((1:ℤ):ℤ⟦X⟧) * mk (sP 2)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 1)) := by
  have h := ps_step (sP 2) (fun N => (1:ℤ) * sP 2 N) (fun N => (1:ℤ) * sP 1 N) 1
    (fun N hN => by simp only [sP_vanish 1 N hN, mul_zero, add_zero])
    (fun N => by rw [sP_succ 1 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_P3 : mk (sP 3) = X^3 * (((1:ℤ):ℤ⟦X⟧) * mk (sP 3)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 2)) := by
  have h := ps_step (sP 3) (fun N => (1:ℤ) * sP 3 N) (fun N => (1:ℤ) * sP 2 N) 2
    (fun N hN => by simp only [sP_vanish 2 N hN, mul_zero, add_zero])
    (fun N => by rw [sP_succ 2 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_P4 : mk (sP 4) = X^4 * (((1:ℤ):ℤ⟦X⟧) * mk (sP 4)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 3)) := by
  have h := ps_step (sP 4) (fun N => (1:ℤ) * sP 4 N) (fun N => (1:ℤ) * sP 3 N) 3
    (fun N hN => by simp only [sP_vanish 3 N hN, mul_zero, add_zero])
    (fun N => by rw [sP_succ 3 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_P5 : mk (sP 5) = X^5 * (((1:ℤ):ℤ⟦X⟧) * mk (sP 5)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 4)) := by
  have h := ps_step (sP 5) (fun N => (1:ℤ) * sP 5 N) (fun N => (1:ℤ) * sP 4 N) 4
    (fun N hN => by simp only [sP_vanish 4 N hN, mul_zero, add_zero])
    (fun N => by rw [sP_succ 4 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

lemma rel_S4 : mk (sS 4) = X^4 * (((1:ℤ):ℤ⟦X⟧) * mk (sS 4) + ((1:ℤ):ℤ⟦X⟧) * mk (sP 4)) + X * (((1:ℤ):ℤ⟦X⟧) * mk (sP 3)) := by
  have h := ps_step (sS 4) (fun N => (1:ℤ) * sS 4 N + (1:ℤ) * sP 4 N) (fun N => (1:ℤ) * sP 3 N) 3
    (fun N hN => by simp only [sP_vanish 3 N hN, mul_zero, add_zero])
    (fun N => by rw [sS_succ 3 N]; split_ifs <;> first | rfl | (push_cast; ring))
  simp only [mk_add, mk_zmul] at h
  exact h

def bseq : ℕ → ℤ := fun N => (1:ℤ) * sK 5 N
lemma aeq (n : ℕ) : (a n : ℤ) = bseq (n) := by
  simp only [bseq, sK, one_mul, a, nest_succ2, nest_one, Nat.cast_sum, zero_add, Nat.reduceAdd]
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_Icc]; try omega) (fun v0 hv0 => ?_)
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_Icc]; try omega) (fun v1 hv1 => ?_)
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_Icc]; try omega) (fun v2 hv2 => ?_)
  refine Finset.sum_congr (by ext x; simp only [Finset.mem_Icc]; try omega) (fun v3 hv3 => ?_)
  simp only [Finset.mem_Icc] at hv0 hv1 hv2 hv3
  rw [if_pos (by omega)]
  simp [wK]

theorem keyB : (1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (-2:ℤ⟦X⟧) * X^4 + (-1:ℤ⟦X⟧) * X^5 + (2:ℤ⟦X⟧) * X^6 + (4:ℤ⟦X⟧) * X^7 + (3:ℤ⟦X⟧) * X^8 + (2:ℤ⟦X⟧) * X^9 + (-2:ℤ⟦X⟧) * X^10 + (-5:ℤ⟦X⟧) * X^11 + (-5:ℤ⟦X⟧) * X^12 + (-2:ℤ⟦X⟧) * X^13 + (2:ℤ⟦X⟧) * X^14 + (3:ℤ⟦X⟧) * X^15 + (4:ℤ⟦X⟧) * X^16 + (2:ℤ⟦X⟧) * X^17 + (-1:ℤ⟦X⟧) * X^18 + (-2:ℤ⟦X⟧) * X^19 + (-1:ℤ⟦X⟧) * X^20 + (-1:ℤ⟦X⟧) * X^21 + X^23) * mk bseq = (X^5 + X^6 + X^7 + X^8 + X^9 + X^10 + X^11 + X^12 + X^13) := by
  have hD_P0 : (1:ℤ⟦X⟧) * mk (sP 0) = 1 := by rw [mkP0]; ring
  have hD_P1 : (1 + (-1:ℤ⟦X⟧) * X) * mk (sP 1) = (X) := by
    linear_combination (1) * rel_P1 + (X) * hD_P0
  have hD_P2 : ((-1:ℤ⟦X⟧) + X + X^2 + (-1:ℤ⟦X⟧) * X^3) * mk (sP 2) = ((-1:ℤ⟦X⟧) * X^2) := by
    linear_combination ((-1:ℤ⟦X⟧) + X) * rel_P2 + ((-1:ℤ⟦X⟧) * X) * hD_P1
  have hD_P3 : (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + X^4 + X^5 + (-1:ℤ⟦X⟧) * X^6) * mk (sP 3) = (X^3) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + X^3) * rel_P3 + ((-1:ℤ⟦X⟧) * X) * hD_P2
  have hD_P4 : ((-1:ℤ⟦X⟧) + X + X^2 + (-2:ℤ⟦X⟧) * X^5 + X^8 + X^9 + (-1:ℤ⟦X⟧) * X^10) * mk (sP 4) = ((-1:ℤ⟦X⟧) * X^4) := by
    linear_combination ((-1:ℤ⟦X⟧) + X + X^2 + (-1:ℤ⟦X⟧) * X^4 + (-1:ℤ⟦X⟧) * X^5 + X^6) * rel_P4 + ((-1:ℤ⟦X⟧) * X) * hD_P3
  have hD_P5 : (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + X^5 + X^6 + X^7 + (-1:ℤ⟦X⟧) * X^8 + (-1:ℤ⟦X⟧) * X^9 + (-1:ℤ⟦X⟧) * X^10 + X^13 + X^14 + (-1:ℤ⟦X⟧) * X^15) * mk (sP 5) = (X^5) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + (2:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^8 + (-1:ℤ⟦X⟧) * X^9 + X^10) * rel_P5 + ((-1:ℤ⟦X⟧) * X) * hD_P4
  have hD_S4 : (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^4 + (3:ℤ⟦X⟧) * X^5 + X^6 + (-1:ℤ⟦X⟧) * X^8 + (-3:ℤ⟦X⟧) * X^9 + X^10 + X^12 + X^13 + (-1:ℤ⟦X⟧) * X^14) * mk (sS 4) = (X^4) := by
    linear_combination (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + (2:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^8 + (-1:ℤ⟦X⟧) * X^9 + X^10) * rel_S4 + ((-1:ℤ⟦X⟧) * X^4) * hD_P4 + (X + (-1:ℤ⟦X⟧) * X^5) * hD_P3
  have hD_K5 : ((-1:ℤ⟦X⟧) + X^2 + X^3 + (2:ℤ⟦X⟧) * X^4 + X^5 + (-2:ℤ⟦X⟧) * X^6 + (-4:ℤ⟦X⟧) * X^7 + (-3:ℤ⟦X⟧) * X^8 + (-2:ℤ⟦X⟧) * X^9 + (2:ℤ⟦X⟧) * X^10 + (5:ℤ⟦X⟧) * X^11 + (5:ℤ⟦X⟧) * X^12 + (2:ℤ⟦X⟧) * X^13 + (-2:ℤ⟦X⟧) * X^14 + (-3:ℤ⟦X⟧) * X^15 + (-4:ℤ⟦X⟧) * X^16 + (-2:ℤ⟦X⟧) * X^17 + X^18 + (2:ℤ⟦X⟧) * X^19 + X^20 + X^21 + (-1:ℤ⟦X⟧) * X^23) * mk (sK 5) = ((-1:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^6 + (-1:ℤ⟦X⟧) * X^7 + (-1:ℤ⟦X⟧) * X^8 + (-1:ℤ⟦X⟧) * X^9 + (-1:ℤ⟦X⟧) * X^10 + (-1:ℤ⟦X⟧) * X^11 + (-1:ℤ⟦X⟧) * X^12 + (-1:ℤ⟦X⟧) * X^13) := by
    linear_combination ((-1:ℤ⟦X⟧) + X^2 + X^3 + (2:ℤ⟦X⟧) * X^4 + (-2:ℤ⟦X⟧) * X^6 + (-3:ℤ⟦X⟧) * X^7 + (-2:ℤ⟦X⟧) * X^8 + (2:ℤ⟦X⟧) * X^10 + (3:ℤ⟦X⟧) * X^11 + (2:ℤ⟦X⟧) * X^12 + (-2:ℤ⟦X⟧) * X^14 + (-1:ℤ⟦X⟧) * X^15 + (-1:ℤ⟦X⟧) * X^16 + X^18) * rel_K5 + ((-1:ℤ⟦X⟧) * X^5 + (-1:ℤ⟦X⟧) * X^6 + (-1:ℤ⟦X⟧) * X^7 + (-1:ℤ⟦X⟧) * X^8) * hD_P5 + ((-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (-1:ℤ⟦X⟧) * X^4 + (-1:ℤ⟦X⟧) * X^5) * hD_S4
  have hb : mk bseq = ((1:ℤ):ℤ⟦X⟧) * mk (sK 5) := by
    unfold bseq
    simp only [mk_add, mk_zmul]
  rw [hb]
  linear_combination (1:ℤ) * (((-1:ℤ⟦X⟧))) * hD_K5
theorem keyQ : (1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + X^3 + (-2:ℤ⟦X⟧) * X^4 + (4:ℤ⟦X⟧) * X^6 + (-1:ℤ⟦X⟧) * X^8 + (3:ℤ⟦X⟧) * X^9 + (-4:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (3:ℤ⟦X⟧) * X^12 + (-1:ℤ⟦X⟧) * X^13 + (4:ℤ⟦X⟧) * X^15 + (-2:ℤ⟦X⟧) * X^17 + X^18 + (-1:ℤ⟦X⟧) * X^19 + (-1:ℤ⟦X⟧) * X^20 + X^21) * mk bseq = (X^5 + X^8 + X^11) := by
  apply mul_left_cancel₀ (ps_ne_zero ((1 + (-1:ℤ⟦X⟧) * X^2 + (-1:ℤ⟦X⟧) * X^3 + (-2:ℤ⟦X⟧) * X^4 + (-1:ℤ⟦X⟧) * X^5 + (2:ℤ⟦X⟧) * X^6 + (4:ℤ⟦X⟧) * X^7 + (3:ℤ⟦X⟧) * X^8 + (2:ℤ⟦X⟧) * X^9 + (-2:ℤ⟦X⟧) * X^10 + (-5:ℤ⟦X⟧) * X^11 + (-5:ℤ⟦X⟧) * X^12 + (-2:ℤ⟦X⟧) * X^13 + (2:ℤ⟦X⟧) * X^14 + (3:ℤ⟦X⟧) * X^15 + (4:ℤ⟦X⟧) * X^16 + (2:ℤ⟦X⟧) * X^17 + (-1:ℤ⟦X⟧) * X^18 + (-2:ℤ⟦X⟧) * X^19 + (-1:ℤ⟦X⟧) * X^20 + (-1:ℤ⟦X⟧) * X^21 + X^23)) (by simp))
  linear_combination ((1 + (-1:ℤ⟦X⟧) * X + (-1:ℤ⟦X⟧) * X^2 + X^3 + (-2:ℤ⟦X⟧) * X^4 + (4:ℤ⟦X⟧) * X^6 + (-1:ℤ⟦X⟧) * X^8 + (3:ℤ⟦X⟧) * X^9 + (-4:ℤ⟦X⟧) * X^10 + (-4:ℤ⟦X⟧) * X^11 + (3:ℤ⟦X⟧) * X^12 + (-1:ℤ⟦X⟧) * X^13 + (4:ℤ⟦X⟧) * X^15 + (-2:ℤ⟦X⟧) * X^17 + X^18 + (-1:ℤ⟦X⟧) * X^19 + (-1:ℤ⟦X⟧) * X^20 + X^21)) * keyB
theorem keyQ' : mk bseq - ((1:ℤ):ℤ⟦X⟧) * (X^1 * mk bseq) - ((1:ℤ):ℤ⟦X⟧) * (X^2 * mk bseq) - ((-1:ℤ):ℤ⟦X⟧) * (X^3 * mk bseq) - ((2:ℤ):ℤ⟦X⟧) * (X^4 * mk bseq) - ((-4:ℤ):ℤ⟦X⟧) * (X^6 * mk bseq) - ((1:ℤ):ℤ⟦X⟧) * (X^8 * mk bseq) - ((-3:ℤ):ℤ⟦X⟧) * (X^9 * mk bseq) - ((4:ℤ):ℤ⟦X⟧) * (X^10 * mk bseq) - ((4:ℤ):ℤ⟦X⟧) * (X^11 * mk bseq) - ((-3:ℤ):ℤ⟦X⟧) * (X^12 * mk bseq) - ((1:ℤ):ℤ⟦X⟧) * (X^13 * mk bseq) - ((-4:ℤ):ℤ⟦X⟧) * (X^15 * mk bseq) - ((2:ℤ):ℤ⟦X⟧) * (X^17 * mk bseq) - ((-1:ℤ):ℤ⟦X⟧) * (X^18 * mk bseq) - ((1:ℤ):ℤ⟦X⟧) * (X^19 * mk bseq) - ((1:ℤ):ℤ⟦X⟧) * (X^20 * mk bseq) - ((-1:ℤ):ℤ⟦X⟧) * (X^21 * mk bseq) = (((1:ℤ):ℤ⟦X⟧) * X^5 + ((1:ℤ):ℤ⟦X⟧) * X^8 + ((1:ℤ):ℤ⟦X⟧) * X^11) := by
  linear_combination keyQ
theorem key (n : ℕ) (hn : 20 < n) : (a n : ℤ) = (1:ℤ) * (a (n - 1) : ℤ) + (1:ℤ) * (a (n - 2) : ℤ) + (-1:ℤ) * (a (n - 3) : ℤ) + (2:ℤ) * (a (n - 4) : ℤ) + (-4:ℤ) * (a (n - 6) : ℤ) + (1:ℤ) * (a (n - 8) : ℤ) + (-3:ℤ) * (a (n - 9) : ℤ) + (4:ℤ) * (a (n - 10) : ℤ) + (4:ℤ) * (a (n - 11) : ℤ) + (-3:ℤ) * (a (n - 12) : ℤ) + (1:ℤ) * (a (n - 13) : ℤ) + (-4:ℤ) * (a (n - 15) : ℤ) + (2:ℤ) * (a (n - 17) : ℤ) + (-1:ℤ) * (a (n - 18) : ℤ) + (1:ℤ) * (a (n - 19) : ℤ) + (1:ℤ) * (a (n - 20) : ℤ) + (-1:ℤ) * (a (n - 21) : ℤ) := by
  have h := congrArg (coeff (n)) keyQ'
  simp only [map_sub, map_add, coeff_zmul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 10 ≤ n by omega), if_pos (show 11 ≤ n by omega), if_pos (show 12 ≤ n by omega), if_pos (show 13 ≤ n by omega), if_pos (show 15 ≤ n by omega), if_pos (show 17 ≤ n by omega), if_pos (show 18 ≤ n by omega), if_pos (show 19 ≤ n by omega), if_pos (show 20 ≤ n by omega), if_pos (show 21 ≤ n by omega), if_neg (show n ≠ 5 from by omega), if_neg (show n ≠ 8 from by omega), if_neg (show n ≠ 11 from by omega), mul_zero, add_zero, sub_zero] at h
  have e0 : bseq (n) = (a n : ℤ) := (aeq n).symm
  have e1 : bseq (n - 1) = (a (n - 1) : ℤ) := by rw [aeq (n - 1)] <;> (try (congr 1; omega))
  have e2 : bseq (n - 2) = (a (n - 2) : ℤ) := by rw [aeq (n - 2)] <;> (try (congr 1; omega))
  have e3 : bseq (n - 3) = (a (n - 3) : ℤ) := by rw [aeq (n - 3)] <;> (try (congr 1; omega))
  have e4 : bseq (n - 4) = (a (n - 4) : ℤ) := by rw [aeq (n - 4)] <;> (try (congr 1; omega))
  have e6 : bseq (n - 6) = (a (n - 6) : ℤ) := by rw [aeq (n - 6)] <;> (try (congr 1; omega))
  have e8 : bseq (n - 8) = (a (n - 8) : ℤ) := by rw [aeq (n - 8)] <;> (try (congr 1; omega))
  have e9 : bseq (n - 9) = (a (n - 9) : ℤ) := by rw [aeq (n - 9)] <;> (try (congr 1; omega))
  have e10 : bseq (n - 10) = (a (n - 10) : ℤ) := by rw [aeq (n - 10)] <;> (try (congr 1; omega))
  have e11 : bseq (n - 11) = (a (n - 11) : ℤ) := by rw [aeq (n - 11)] <;> (try (congr 1; omega))
  have e12 : bseq (n - 12) = (a (n - 12) : ℤ) := by rw [aeq (n - 12)] <;> (try (congr 1; omega))
  have e13 : bseq (n - 13) = (a (n - 13) : ℤ) := by rw [aeq (n - 13)] <;> (try (congr 1; omega))
  have e15 : bseq (n - 15) = (a (n - 15) : ℤ) := by rw [aeq (n - 15)] <;> (try (congr 1; omega))
  have e17 : bseq (n - 17) = (a (n - 17) : ℤ) := by rw [aeq (n - 17)] <;> (try (congr 1; omega))
  have e18 : bseq (n - 18) = (a (n - 18) : ℤ) := by rw [aeq (n - 18)] <;> (try (congr 1; omega))
  have e19 : bseq (n - 19) = (a (n - 19) : ℤ) := by rw [aeq (n - 19)] <;> (try (congr 1; omega))
  have e20 : bseq (n - 20) = (a (n - 20) : ℤ) := by rw [aeq (n - 20)] <;> (try (congr 1; omega))
  have e21 : bseq (n - 21) = (a (n - 21) : ℤ) := by rw [aeq (n - 21)] <;> (try (congr 1; omega))
  rw [e0] at h
  rw [e1] at h
  rw [e2] at h
  rw [e3] at h
  rw [e4] at h
  rw [e6] at h
  rw [e8] at h
  rw [e9] at h
  rw [e10] at h
  rw [e11] at h
  rw [e12] at h
  rw [e13] at h
  rw [e15] at h
  rw [e17] at h
  rw [e18] at h
  rw [e19] at h
  rw [e20] at h
  rw [e21] at h
  linarith

end OMA.S_oeis_a308824

theorem OMA.solution : type_of% @OMA.S_oeis_a308824.main := by
  intro n hn
  have := OMA.S_oeis_a308824.key n hn
  linarith
