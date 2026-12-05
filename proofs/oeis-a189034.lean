import OMAStatements.S_oeis_a189034
import Mathlib

/-!
Proof of the conjecture in OEIS A189034 / A095076 (Kimberling): the zero-one sequence s with
s(1) = 0, s(p(k)) = s(k), s(q(k)) = 1 - s(k) (p, q the lower and upper Wythoff sequences) is
s(n) = A095076(n-1), the parity of the number of terms in the Zeckendorf representation of n-1.

Write Z(m) for the Zeckendorf index list of m and L(m) = sum of fib(i+1) over i in Z(m).
* `L m - phi * m` is the sum of psi^i over Z(m), which lies strictly between -psi^2 and -psi
  (an induction on the list with the bound depending on the head). Hence p(m+1) = L(m) + 1.
* q(m+1) = p(m+1) + m + 1 = L2(m) + 2 with L2(m) the sum of fib(i+2) over Z(m).
* Z(L m) is Z(m) shifted by one and Z(L2 m + 1) is Z(m) shifted by two followed by 2,
  so the parity rules hold.
* Conversely every Zeckendorf list is a shifted list or a twice-shifted list followed by 2,
  so every n >= 2 is p(k) or q(k) with k < n, and any s obeying the rules is determined.
-/

namespace OMA.A189034Proof

open OMA.S_oeis_a189034 Real List

/-- `x = -psi = 1/phi`. -/
theorem x_pos : 0 < -goldenConj := by linarith [goldenConj_neg]

theorem x_lt_one : -goldenConj < 1 := by linarith [neg_one_lt_goldenConj]

theorem x_sq : (-goldenConj) + (-goldenConj) ^ 2 = 1 := by
  have := goldenConj_sq
  have h := goldenRatio_add_goldenConj
  nlinarith

/-- `x^(k+1) + x^a ≤ x^k` when `k + 2 ≤ a`. -/
theorem key_ineq (k a : ℕ) (h : k + 2 ≤ a) :
    (-goldenConj) ^ (k + 1) + (-goldenConj) ^ a ≤ (-goldenConj) ^ k := by
  have h1 : (-goldenConj) ^ a ≤ (-goldenConj) ^ (k + 2) :=
    pow_le_pow_of_le_one x_pos.le x_lt_one.le h
  have h2 : (-goldenConj) ^ (k + 1) + (-goldenConj) ^ (k + 2) = (-goldenConj) ^ k := by
    have := x_sq
    calc (-goldenConj) ^ (k + 1) + (-goldenConj) ^ (k + 2)
        = (-goldenConj) ^ k * ((-goldenConj) + (-goldenConj) ^ 2) := by ring
      _ = (-goldenConj) ^ k := by rw [this, mul_one]
  linarith

theorem xpow_le (a b : ℕ) (h : a ≤ b) : (-goldenConj) ^ b ≤ (-goldenConj) ^ a :=
  pow_le_pow_of_le_one x_pos.le x_lt_one.le h

theorem psi_pow (h : ℕ) :
    goldenConj ^ h = (-goldenConj) ^ h ∨ goldenConj ^ h = -(-goldenConj) ^ h := by
  rcases Nat.even_or_odd h with he | ho
  · left; rw [he.neg_pow]
  · right; rw [ho.neg_pow, neg_neg]

/-- Sum of psi^i over a list. -/
noncomputable def S (l : List ℕ) : ℝ := (l.map (fun i => goldenConj ^ i)).sum

instance zrTrans : IsTrans ℕ (fun a b : ℕ => b + 2 ≤ a) := ⟨fun _ _ _ h1 h2 => by omega⟩

theorem zr_iff (l : List ℕ) :
    l.IsZeckendorfRep ↔ l.Pairwise (fun a b => b + 2 ≤ a) ∧ ∀ a ∈ l, 2 ≤ a := by
  unfold List.IsZeckendorfRep
  rw [List.isChain_iff_pairwise, List.pairwise_append]
  simp

theorem bound : ∀ (l : List ℕ) (a : ℕ), l.Pairwise (fun a b => b + 2 ≤ a) → (∀ i ∈ l, 2 ≤ i) →
    (∀ i ∈ l, i < a) → 2 ≤ a →
    -(-goldenConj) ^ 2 + (-goldenConj) ^ a ≤ S l ∧ S l ≤ (-goldenConj) - (-goldenConj) ^ a
  | [], a, _, _, _, ha => by
    simp only [S, List.map_nil, List.sum_nil]
    have h1 := xpow_le 2 a ha
    have h2 := xpow_le 1 a (by omega)
    simp only [pow_one] at h2
    constructor <;> linarith
  | h :: t, a, hp, h2, hlt, ha => by
    rw [List.pairwise_cons] at hp
    have hh2 : 2 ≤ h := h2 h (by simp)
    have hha : h < a := hlt h (by simp)
    have hS : S (h :: t) = goldenConj ^ h + S t := by simp [S]
    rw [hS]
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have hk := key_ineq k a (by omega)
    rcases t with _ | ⟨b, t'⟩
    · simp only [S, List.map_nil, List.sum_nil, add_zero]
      have e1 := xpow_le 2 a ha
      have e2 := xpow_le 1 a (by omega)
      have e3 := xpow_le 1 k (by omega)
      have e4 := xpow_le 2 (k + 1) (by omega)
      have e5 := xpow_le 2 k
      simp only [pow_one] at e2 e3
      have p0 : 0 ≤ (-goldenConj) ^ (k + 1) := pow_nonneg x_pos.le _
      rcases psi_pow (k + 1) with e | e <;> rw [e]
      · constructor <;> linarith
      · -- odd, so k + 1 ≥ 3
        have hk3 : 2 ≤ k := by
          by_contra hc
          have : k = 1 := by omega
          subst this
          rcases e with e
          have : goldenConj ^ 2 = -(-goldenConj) ^ 2 := e
          have hp2 : 0 < goldenConj ^ 2 := by nlinarith [goldenConj_neg]
          nlinarith [x_pos]
        have e6 := xpow_le 2 k hk3
        constructor <;> linarith
    · have hb : b + 2 ≤ k + 1 := hp.1 b (by simp)
      have ih := bound (b :: t') k hp.2 (fun i hi => h2 i (by simp [hi]))
        (fun i hi => by
          rcases List.mem_cons.1 hi with rfl | hi
          · omega
          · have := hp.1 i (by simp [hi]); omega)
        (by have := h2 b (by simp); omega)
      have e1 := xpow_le k a (by omega)
      have p0 : 0 ≤ (-goldenConj) ^ (k + 1) := pow_nonneg x_pos.le _
      rcases psi_pow (k + 1) with e | e <;> rw [e]
      · constructor <;> linarith [ih.1, ih.2]
      · constructor <;> linarith [ih.1, ih.2]


theorem S_eq (l : List ℕ) :
    (((l.map (fun i => Nat.fib (i + 1))).sum : ℕ) : ℝ) - goldenRatio * (((l.map Nat.fib).sum : ℕ) : ℝ)
      = S l := by
  induction l with
  | nil => simp [S]
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, S] at ih ⊢
    rw [← fib_succ_sub_goldenRatio_mul_fib h, ← ih]
    ring

theorem sum_two (l : List ℕ) :
    (l.map (fun i => Nat.fib (i + 1))).sum + (l.map Nat.fib).sum
      = (l.map (fun i => Nat.fib (i + 2))).sum := by
  induction l with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.fib_add_two (n := h)]
    omega

theorem sum_le_shift (l : List ℕ) :
    (l.map Nat.fib).sum ≤ (l.map (fun i => Nat.fib (i + 1))).sum := by
  induction l with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons]
    have := Nat.fib_le_fib_succ (n := h)
    omega

theorem sum_lt_shift (l : List ℕ) (h2 : ∀ i ∈ l, 2 ≤ i) (hne : l ≠ []) :
    (l.map Nat.fib).sum < (l.map (fun i => Nat.fib (i + 1))).sum := by
  rcases l with _ | ⟨h, t⟩
  · exact absurd rfl hne
  · simp only [List.map_cons, List.sum_cons]
    have := Nat.fib_lt_fib_succ (h2 h (by simp))
    have := sum_le_shift t
    omega

/-- L(m): the Zeckendorf digits of m shifted by one place. -/
def L (m : ℕ) : ℕ := ((Nat.zeckendorf m).map (fun i => Nat.fib (i + 1))).sum

theorem p_eq (m : ℕ) : p (m + 1) = L m + 1 := by
  unfold p
  rw [Nat.floor_eq_iff (by positivity)]
  have hS := S_eq (Nat.zeckendorf m)
  rw [Nat.sum_zeckendorf_fib] at hS
  have hz := (zr_iff _).1 (Nat.isZeckendorfRep_zeckendorf m)
  have hb := bound (Nat.zeckendorf m) (m + 2) hz.1 hz.2 (fun i hi => by
      have h1 : Nat.fib i ≤ ((Nat.zeckendorf m).map Nat.fib).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hi)
      rw [Nat.sum_zeckendorf_fib] at h1
      have := Nat.le_fib_add_one i
      omega) (by omega)
  have hx : 0 < (-goldenConj) ^ (m + 2) := pow_pos x_pos _
  have hsq := x_sq
  have hpq := goldenRatio_add_goldenConj
  have hS' : (L m : ℝ) - goldenRatio * m = S (Nat.zeckendorf m) := hS
  simp only [Nat.cast_add, Nat.cast_one]
  constructor <;> nlinarith [hb.1, hb.2]

theorem q_eq (m : ℕ) : q (m + 1) = L m + m + 2 := by
  unfold q
  rw [goldenRatio_sq, show ((m + 1 : ℕ) : ℝ) * (goldenRatio + 1)
      = ((m + 1 : ℕ) : ℝ) * goldenRatio + ((m + 1 : ℕ) : ℝ) by ring,
    Nat.floor_add_natCast (by positivity)]
  have := p_eq m
  unfold p at this
  rw [this]
  omega

theorem zeck_shift1 (m : ℕ) : Nat.zeckendorf (L m) = (Nat.zeckendorf m).map (· + 1) := by
  have hz := (zr_iff _).1 (Nat.isZeckendorfRep_zeckendorf m)
  have hv : ((Nat.zeckendorf m).map (· + 1)).IsZeckendorfRep := by
    rw [zr_iff, List.pairwise_map]
    refine ⟨hz.1.imp (fun h => by omega), ?_⟩
    simp only [List.mem_map]
    rintro a ⟨b, hb, rfl⟩
    have := hz.2 b hb
    omega
  conv_rhs => rw [← Nat.zeckendorf_sum_fib hv]
  unfold L
  simp [List.map_map, Function.comp_def]

theorem zeck_shift2 (m : ℕ) :
    Nat.zeckendorf (L m + m + 1) = (Nat.zeckendorf m).map (· + 2) ++ [2] := by
  have hz := (zr_iff _).1 (Nat.isZeckendorfRep_zeckendorf m)
  have hv : ((Nat.zeckendorf m).map (· + 2) ++ [2]).IsZeckendorfRep := by
    rw [zr_iff, List.pairwise_append, List.pairwise_map]
    refine ⟨⟨hz.1.imp (fun h => by omega), by simp, ?_⟩, ?_⟩
    · simp only [List.mem_map, List.mem_singleton]
      rintro a ⟨b, hb, rfl⟩ c rfl
      have := hz.2 b hb
      omega
    · simp only [List.mem_append, List.mem_map, List.mem_singleton]
      rintro a (⟨b, hb, rfl⟩ | rfl)
      · have := hz.2 b hb
        omega
      · omega
  conv_rhs => rw [← Nat.zeckendorf_sum_fib hv]
  congr 1
  have h1 := sum_two (Nat.zeckendorf m)
  rw [Nat.sum_zeckendorf_fib] at h1
  unfold L
  simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Function.comp_def]
  rw [← h1]
  simp

theorem decomp (Z : List ℕ) (hZ : Z.IsZeckendorfRep) :
    (∃ W : List ℕ, W.IsZeckendorfRep ∧ Z = W.map (· + 1)) ∨
      (∃ W : List ℕ, W.IsZeckendorfRep ∧ Z = W.map (· + 2) ++ [2]) := by
  rw [zr_iff] at hZ
  by_cases h2 : 2 ∈ Z
  · right
    obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 h2
    rw [List.pairwise_append, List.pairwise_cons] at hZ
    obtain ⟨⟨hs, ⟨ht1, ht⟩, hst⟩, hge⟩ := hZ
    have htn : t = [] := by
      rcases t with _ | ⟨c, t'⟩
      · rfl
      · have := ht1 c (by simp)
        have := hge c (by simp)
        omega
    subst htn
    have h4 : ∀ a ∈ s, 4 ≤ a := fun a ha => hst a ha 2 (by simp)
    refine ⟨s.map (· - 2), ?_, ?_⟩
    · rw [zr_iff, List.pairwise_map]
      refine ⟨hs.imp_of_mem (fun ha hb h => by have := h4 _ ha; have := h4 _ hb; omega), ?_⟩
      simp only [List.mem_map]
      rintro a ⟨b, hb, rfl⟩
      have := h4 b hb
      omega
    · rw [List.map_map]
      congr 1
      conv_lhs => rw [← List.map_id s]
      exact List.map_congr_left (fun a ha => by have := h4 a ha; simp; omega)
  · left
    have h3 : ∀ a ∈ Z, 3 ≤ a := fun a ha => by
      have := hZ.2 a ha
      have : a ≠ 2 := fun h => h2 (h ▸ ha)
      omega
    refine ⟨Z.map (· - 1), ?_, ?_⟩
    · rw [zr_iff, List.pairwise_map]
      refine ⟨hZ.1.imp_of_mem (fun ha hb h => by have := h3 _ ha; have := h3 _ hb; omega), ?_⟩
      simp only [List.mem_map]
      rintro a ⟨b, hb, rfl⟩
      have := h3 b hb
      omega
    · rw [List.map_map]
      conv_lhs => rw [← List.map_id Z]
      exact List.map_congr_left (fun a ha => by have := h3 a ha; simp; omega)

theorem rules : Rules (fun n => zpar (n - 1)) := by
  refine ⟨by simp [zpar], fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    show zpar (p (m + 1) - 1) = zpar (m + 1 - 1)
    rw [p_eq]
    simp only [Nat.add_sub_cancel]
    unfold zpar
    rw [zeck_shift1, List.length_map]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    show zpar (q (m + 1) - 1) = 1 - zpar (m + 1 - 1)
    rw [q_eq, show L m + m + 2 - 1 = L m + m + 1 by omega]
    simp only [Nat.add_sub_cancel]
    unfold zpar
    rw [zeck_shift2, List.length_append, List.length_map]
    simp only [List.length_singleton]
    omega

theorem uniq (s : ℕ → ℕ) (hs : Rules s) : ∀ n : ℕ, 1 ≤ n → s n = zpar (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [hs.1]
    simp [zpar]
  · have hr := Nat.sum_zeckendorf_fib (n - 1)
    have hrl : zpar (n - 1) = (Nat.zeckendorf (n - 1)).length % 2 := rfl
    rcases decomp _ (Nat.isZeckendorfRep_zeckendorf (n - 1)) with ⟨W, hW, hZ⟩ | ⟨W, hW, hZ⟩
    · have hm := Nat.zeckendorf_sum_fib hW
      set m := (W.map Nat.fib).sum with hmdef
      rw [hZ, List.map_map] at hr
      have hL : L m = n - 1 := by
        unfold L
        rw [hm, ← hr]
        rfl
      have hW2 : ∀ i ∈ W, 2 ≤ i := ((zr_iff W).1 hW).2
      have hne : W ≠ [] := by
        rintro rfl
        simp at hr
        omega
      have hlt := sum_lt_shift W hW2 hne
      have hlt' : m < n - 1 := by
        rw [← hL]
        unfold L
        rw [hm]
        exact hlt
      have hpn : p (m + 1) = n := by rw [p_eq, hL]; omega
      rw [← hpn, hs.2.1 (m + 1) (by omega), ih (m + 1) (by omega) (by omega), hpn, hrl, hZ,
        List.length_map]
      simp only [Nat.add_sub_cancel]
      unfold zpar
      rw [hm]
    · have hm := Nat.zeckendorf_sum_fib hW
      set m := (W.map Nat.fib).sum with hmdef
      have h2 := sum_two W
      have hL : L m + m + 1 = n - 1 := by
        unfold L
        rw [hm]
        rw [hZ] at hr
        simp only [List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Function.comp_def] at hr
        have : Nat.fib 2 = 1 := rfl
        omega
      have hqn : q (m + 1) = n := by rw [q_eq]; omega
      rw [← hqn, hs.2.2 (m + 1) (by omega), ih (m + 1) (by omega) (by omega), hqn, hrl, hZ,
        List.length_append, List.length_map]
      simp only [Nat.add_sub_cancel, List.length_singleton]
      unfold zpar
      rw [hm]
      omega

end OMA.A189034Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a189034.main :=
  ⟨OMA.A189034Proof.rules, OMA.A189034Proof.uniq⟩
