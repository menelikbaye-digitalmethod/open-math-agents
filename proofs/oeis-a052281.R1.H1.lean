import OMAReductions.R_oeis_a052281_R1
import Mathlib

open Finset

namespace A52

def Rset (n : ℕ) : Set (Fin 6 → ℕ) :=
  {x : Fin 6 → ℕ | (0 < x 0 ∧ x 0<x 1 ∧ x 1<x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧ x 3+x 4<x 1+x 2 ∧ x 3+x 5<x 0+x 2 ∧ x 4+x 5<x 0+x 1) ∧ x 0+x 1+x 2=n}

def D2 (P Q M : ℕ) : Finset (ℕ × ℕ) :=
  ((range (P+1)) ×ˢ (range (Q+1))).filter (fun t => t.1 + t.2 ≤ M)

def P3 (a b c : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (2*a+b+1)) ×ˢ (range (2*a+b+c+2)) ×ˢ (range (2*a+b+1))).filter
    (fun t => t.2.1 + t.2.2 ≤ 2*a+2*b+c+2 ∧ t.2.1 + t.1 ≤ 2*a+b+c+1 ∧ t.2.2 + t.1 ≤ 2*a+b)

lemma card_row (P M q : ℕ) :
    ((range (P+1)).filter (fun p => p + q ≤ M)).card = min (P+1) (M+1-q) := by
  have : (range (P+1)).filter (fun p => p + q ≤ M) = range (min (P+1) (M+1-q)) := by
    ext p
    simp only [mem_filter, mem_range, lt_min_iff]
    omega
  rw [this, card_range]

lemma D2_succ (P Q M : ℕ) :
    (D2 P (Q+1) M).card = (D2 P Q M).card + min (P+1) (M+1-(Q+1)) := by
  rw [← card_row P M (Q+1)]
  have hdisj : Disjoint (D2 P Q M)
      (((range (P+1)).filter (fun p => p + (Q+1) ≤ M)).image (fun p => (p, Q+1))) := by
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [D2, mem_filter, mem_product, mem_range] at h1
    simp only [mem_image, mem_filter, mem_range, Prod.mk.injEq] at h2
    obtain ⟨p', _, _, hq⟩ := h2
    omega
  have hun : D2 P (Q+1) M = (D2 P Q M) ∪
      (((range (P+1)).filter (fun p => p + (Q+1) ≤ M)).image (fun p => (p, Q+1))) := by
    ext ⟨p, q⟩
    simp only [D2, mem_union, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hp, hq⟩, hpq⟩
      by_cases h : q = Q+1
      · right; exact ⟨p, ⟨hp, by omega⟩, rfl, h.symm⟩
      · left; exact ⟨⟨hp, by omega⟩, hpq⟩
    · rintro (⟨⟨hp, hq⟩, hpq⟩ | ⟨p', ⟨hp, hpq⟩, rfl, rfl⟩)
      · exact ⟨⟨hp, by omega⟩, hpq⟩
      · exact ⟨⟨hp, by omega⟩, hpq⟩
  rw [hun, card_union_of_disjoint hdisj,
    card_image_of_injective _ (fun p p' h => by simpa using h)]

lemma D2_card (P M : ℕ) (hP : P ≤ M) : ∀ Q : ℕ, Q ≤ M →
    2 * (D2 P Q M).card + (P+Q-M) * (P+Q-M+1) = 2 * (P+1) * (Q+1) := by
  intro Q
  induction Q with
  | zero =>
    intro _
    have h0 : (D2 P 0 M).card = P + 1 := by
      have : D2 P 0 M = (range (P+1)).image (fun p => (p, 0)) := by
        ext ⟨p, q⟩
        simp only [D2, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hp, hq⟩, _⟩
          exact ⟨p, hp, rfl, by omega⟩
        · rintro ⟨p', hp, rfl, rfl⟩
          exact ⟨⟨hp, by omega⟩, by omega⟩
      rw [this, card_image_of_injective _ (fun p p' h => by simpa using h), card_range]
    rw [h0]
    have : P + 0 - M = 0 := by omega
    rw [this]; ring
  | succ Q ih =>
    intro hQ
    have ih' := ih (by omega)
    rw [D2_succ]
    rcases Nat.lt_or_ge (P + Q) M with h | h
    · have e1 : P + Q - M = 0 := by omega
      have e2 : P + (Q+1) - M = 0 := by omega
      have e3 : min (P+1) (M+1-(Q+1)) = P + 1 := by omega
      rw [e1] at ih'
      rw [e2, e3]
      nlinarith [ih']
    · obtain ⟨e, he⟩ : ∃ e, P + Q = M + e := ⟨P + Q - M, by omega⟩
      have e1 : P + Q - M = e := by omega
      have e2 : P + (Q+1) - M = e + 1 := by omega
      obtain ⟨f, hf⟩ : ∃ f, P = e + f := ⟨P - e, by omega⟩
      have e3 : min (P+1) (M+1-(Q+1)) = f := by omega
      rw [e1] at ih'
      rw [e2, e3]
      subst hf
      nlinarith [ih']

lemma P3_card (a b c : ℕ) :
    (P3 a b c).card = ∑ r ∈ range (2*a+b+1),
      (D2 (2*a+b+c+1-r) (2*a+b-r) (2*a+2*b+c+2)).card := by
  have h1 : (P3 a b c).card = ∑ r ∈ range (2*a+b+1),
      (((range (2*a+b+c+2)) ×ˢ (range (2*a+b+1))).filter
        (fun t => t.1 + t.2 ≤ 2*a+2*b+c+2 ∧ t.1 + r ≤ 2*a+b+c+1 ∧ t.2 + r ≤ 2*a+b)).card := by
    simp only [P3, card_filter, sum_product]
  rw [h1]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  congr 1
  ext ⟨p, q⟩
  simp only [D2, mem_filter, mem_product, mem_range]
  omega

def Gq (a b c : ℚ) : ℚ := (12*a^3 + 24*a^2*b + 12*a^2*c + 45*a^2 + 12*a*b^2 + 12*a*b*c + 48*a*b
  + 18*a*c + 45*a + 2*b^3 + 3*b^2*c + 12*b^2 + 9*b*c + 22*b + 6*c + 12)/6

lemma sumBox (x y : ℚ) (K : ℕ) : ∑ r ∈ range K, (x - r + 1) * (y - r + 1)
    = K*(x+1)*(y+1) - (x+y+2)*(K*(K-1)/2) + (K-1)*K*(2*K-1)/6 := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sumTri (z : ℚ) (K : ℕ) : ∑ r ∈ range K, (z - 2*r) * (z + 1 - 2*r)
    = K*z*(z+1) - (2*z+1)*(K*(K-1)) + 2*(K-1)*K*(2*K-1)/3 := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_ite_lt (f : ℕ → ℚ) (a n : ℕ) (h : a ≤ n) :
    ∑ r ∈ range n, (if r < a then f r else 0) = ∑ r ∈ range a, f r := by
  rw [← sum_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_range]
  omega

lemma D2_q (a b c r : ℕ) (hr : r < 2*a+b+1) :
    ((D2 (2*a+b+c+1-r) (2*a+b-r) (2*a+2*b+c+2)).card : ℚ)
      = ((2*a+b+c+1:ℚ) - r + 1) * ((2*a+b:ℚ) - r + 1)
        - (if r < a then ((2*a-1:ℚ) - 2*r) * ((2*a-1:ℚ) + 1 - 2*r) / 2 else 0) := by
  have h := D2_card (2*a+b+c+1-r) (2*a+2*b+c+2) (by omega) (2*a+b-r) (by omega)
  obtain ⟨Pn, hP⟩ : ∃ Pn, Pn = 2*a+b+c+1-r := ⟨_, rfl⟩
  obtain ⟨Qn, hQ⟩ : ∃ Qn, Qn = 2*a+b-r := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Pn + Qn - (2*a+2*b+c+2) := ⟨_, rfl⟩
  rw [← hP, ← hQ] at h ⊢
  rw [← he] at h
  have hP' : (Pn:ℚ) + r = 2*a+b+c+1 := by
    have : Pn + r = 2*a+b+c+1 := by omega
    exact_mod_cast this
  have hQ' : (Qn:ℚ) + r = 2*a+b := by
    have : Qn + r = 2*a+b := by omega
    exact_mod_cast this
  have hq : (2 * ((D2 Pn Qn (2*a+2*b+c+2)).card : ℚ) + e * (e + 1)) = 2 * (Pn + 1) * (Qn + 1) := by
    exact_mod_cast h
  have hPe : (Pn:ℚ) = 2*a+b+c+1 - r := by linarith
  have hQe : (Qn:ℚ) = 2*a+b - r := by linarith
  by_cases hra : r < a
  · rw [if_pos hra]
    have he' : (e:ℚ) + 2*r + 1 = 2*a := by
      have : e + 2*r + 1 = 2*a := by omega
      exact_mod_cast this
    have hee : (e:ℚ) = 2*a - 1 - 2*r := by linarith
    rw [hPe, hQe, hee] at hq
    linear_combination hq / 2
  · rw [if_neg hra]
    have he0 : e = 0 := by omega
    rw [he0] at hq
    rw [hPe, hQe] at hq
    push_cast at hq
    linear_combination hq / 2

lemma P3_q (a b c : ℕ) : ((P3 a b c).card : ℚ) = Gq a b c := by
  rw [P3_card]
  push_cast
  rw [sum_congr rfl (fun r hr => D2_q a b c r (mem_range.1 hr))]
  rw [sum_sub_distrib, sum_ite_lt _ a _ (by omega)]
  have h1 := sumBox (2*a+b+c+1) (2*a+b) (2*a+b+1)
  have h2 := sumTri (2*a-1) a
  rw [h1]
  have h3 : ∑ r ∈ range a, ((2*a-1:ℚ) - 2*r) * ((2*a-1:ℚ) + 1 - 2*r) / 2
      = (∑ r ∈ range a, ((2*a-1:ℚ) - 2*r) * ((2*a-1:ℚ) + 1 - 2*r)) / 2 := by
    rw [sum_div]
  rw [h3, h2]
  unfold Gq
  push_cast
  ring

lemma Rset_small (n : ℕ) (h : n < 6) : (Rset n).ncard = 0 := by
  have : Rset n = ∅ := by
    ext x
    simp only [Rset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [this, Set.ncard_empty]

lemma ncard_R (N : ℕ) : (Rset (N+6)).ncard = ∑ a ∈ range (N+1), ∑ b ∈ range (N+1),
    if 3*a+2*b ≤ N then (P3 a b (N-3*a-2*b)).card else 0 := by
  let I := ((range (N+1)) ×ˢ (range (N+1))).filter (fun ab : ℕ × ℕ => 3*ab.1+2*ab.2 ≤ N)
  let S := I.sigma (fun ab => P3 ab.1 ab.2 (N-3*ab.1-2*ab.2))
  let ψ : (Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) → (Fin 6 → ℕ) := fun s =>
    ![s.1.1+1, s.1.1+s.1.2+2, s.1.1+s.1.2+(N-3*s.1.1-2*s.1.2)+3, s.2.2.1+1, s.2.2.2+1, s.2.1+1]
  have hR : Rset (N+6) = ψ '' (S : Set _) := by
    ext x
    constructor
    · rintro ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩, hs⟩
      refine ⟨⟨(x 0 - 1, x 1 - x 0 - 1), (x 5 - 1, x 3 - 1, x 4 - 1)⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_sigma]
        simp only [I, P3, mem_filter, mem_product, mem_range]
        omega
      · funext i
        fin_cases i <;> simp [ψ] <;> omega
    · rintro ⟨⟨⟨a, b⟩, ⟨r, p, q⟩⟩, hs, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sigma] at hs
      simp only [I, P3, mem_filter, mem_product, mem_range] at hs
      simp only [Rset, Set.mem_setOf_eq, ψ]
      simp
      omega
  have hinj : Set.InjOn ψ (S : Set _) := by
    rintro ⟨⟨a, b⟩, ⟨r, p, q⟩⟩ _ ⟨⟨a', b'⟩, ⟨r', p', q'⟩⟩ _ he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e3 := congrFun he 3
    have e4 := congrFun he 4
    have e5 := congrFun he 5
    simp [ψ] at e0 e1 e3 e4 e5
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    obtain rfl : p = p' := by omega
    obtain rfl : q = q' := by omega
    obtain rfl : r = r' := by omega
    rfl
  rw [hR, Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset, card_sigma, sum_filter,
    sum_product]

def Phi (a u K : ℚ) : ℚ :=
  (2/1)*a^3*K + (2/1)*a^2*u*K + (15/2)*a^2*K + (1/1)*a*u*K^2 + (2/1)*a*u*K + (-2/3)*a*K^3
    + (2/1)*a*K^2 + (37/6)*a*K + (1/6)*u*K^3 + (1/2)*u*K^2 + (1/3)*u*K + (-1/6)*K^4 + (7/6)*K^2
    + (1/1)*K

def PsiE (v w K : ℚ) : ℚ :=
  (1/6)*v*w^3*K + (1/4)*v*w^2*K^2 + (1/4)*v*w^2*K + (1/6)*v*w*K^3 + (1/4)*v*w*K^2
    + (-1/12)*v*w*K + (-21/8)*v*K^4 + (11/4)*v*K^3 + (5/8)*v*K^2 + (-3/4)*v*K + (-1/6)*w^4*K
    + (-1/6)*w^3*K^2 + (1/6)*w^3*K + (1/2)*w^2*K^2 + (2/3)*w^2*K + (-5/4)*w*K^4 + (5/2)*w*K^3
    + (5/12)*w*K^2 + (-2/3)*w*K + (15/2)*K^5 + (-21/1)*K^4 + (61/6)*K^3 + (13/2)*K^2
    + (-19/6)*K

def PsiO (v w K : ℚ) : ℚ :=
  (1/6)*v*w^3*K + (1/4)*v*w^2*K^2 + (5/4)*v*w^2*K + (1/6)*v*w*K^3 + (5/4)*v*w*K^2
    + (35/12)*v*w*K + (-21/8)*v*K^4 + (-9/4)*v*K^3 + (17/8)*v*K^2 + (11/4)*v*K + (-1/6)*w^4*K
    + (-1/6)*w^3*K^2 + (-1/2)*w^3*K + (1/2)*w^2*K^2 + (8/3)*w^2*K + (-5/4)*w*K^4 + (1/2)*w*K^3
    + (77/12)*w*K^2 + (11/1)*w*K + (15/2)*K^5 + (-12/1)*K^4 + (-119/6)*K^3 + (10/1)*K^2
    + (43/3)*K

def cq0 (k : ℚ) : ℚ :=
  (27/1)*k^5 + (585/8)*k^4 + (991/12)*k^3 + (391/8)*k^2 + (185/12)*k + (2/1)

def cq1 (k : ℚ) : ℚ :=
  (27/1)*k^5 + (765/8)*k^4 + (525/4)*k^3 + (687/8)*k^2 + (105/4)*k + (3/1)

def cq2 (k : ℚ) : ℚ :=
  (27/1)*k^5 + (945/8)*k^4 + (819/4)*k^3 + (1399/8)*k^2 + (293/4)*k + (12/1)

def cq3 (k : ℚ) : ℚ :=
  (27/1)*k^5 + (1125/8)*k^4 + (3529/12)*k^3 + (2471/8)*k^2 + (1961/12)*k + (35/1)

def cq4 (k : ℚ) : ℚ :=
  (27/1)*k^5 + (1305/8)*k^4 + (1569/4)*k^3 + (3747/8)*k^2 + (1109/4)*k + (65/1)

def cq5 (k : ℚ) : ℚ :=
  (27/1)*k^5 + (1485/8)*k^4 + (2025/4)*k^3 + (5467/8)*k^2 + (1823/4)*k + (120/1)


lemma sumPhi (a u : ℚ) (K : ℕ) : ∑ b ∈ range K, Gq a b (u - 2*b) = Phi a u K := by
  induction K with
  | zero => simp [Phi]
  | succ K ih => rw [sum_range_succ, ih]; unfold Phi Gq; push_cast; ring

lemma sumPsiE (v w : ℚ) (K : ℕ) :
    ∑ i ∈ range K, Phi (2*i) (v - 6*i) (w - 3*i) = PsiE v w K := by
  induction K with
  | zero => simp [PsiE]
  | succ K ih => rw [sum_range_succ, ih]; unfold PsiE Phi; push_cast; ring

lemma sumPsiO (v w : ℚ) (K : ℕ) :
    ∑ i ∈ range K, Phi (2*i+1) (v - 6*i) (w - 3*i) = PsiO v w K := by
  induction K with
  | zero => simp [PsiO]
  | succ K ih => rw [sum_range_succ, ih]; unfold PsiO Phi; push_cast; ring

lemma sum_ite_P (f : ℕ → ℚ) (n m : ℕ) (h : m ≤ n) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ r, r < n → (P r ↔ r < m)) :
    ∑ r ∈ range n, (if P r then f r else 0) = ∑ r ∈ range m, f r := by
  rw [← sum_ite_lt f m n h]
  apply sum_congr rfl
  intro r hr
  simp only [hP r (mem_range.1 hr)]

def Hq (N a : ℕ) : ℚ := Phi a ((N:ℚ) - 3*a) (((N - 3*a)/2 + 1 : ℕ) : ℚ)

lemma cR_eq (N : ℕ) : ((Rset (N+6)).ncard : ℚ) = ∑ a ∈ range (N/3+1), Hq N a := by
  rw [ncard_R]
  push_cast
  rw [← sum_ite_P (fun a => Hq N a) (N+1) (N/3+1) (by omega) (fun a => 3*a ≤ N)
    (fun r _ => by omega)]
  apply sum_congr rfl
  intro a ha
  by_cases h3 : 3*a ≤ N
  · rw [if_pos h3]
    have h1 : ∀ b ∈ range (N+1), (if 3*a+2*b ≤ N then ((P3 a b (N-3*a-2*b)).card : ℚ) else 0)
        = if 3*a+2*b ≤ N then Gq a b ((N:ℚ) - 3*a - 2*b) else 0 := by
      intro b _
      by_cases hb : 3*a+2*b ≤ N
      · rw [if_pos hb, if_pos hb, P3_q]
        congr 1
        have : N - 3*a - 2*b + (3*a + 2*b) = N := by omega
        have h' : ((N - 3*a - 2*b : ℕ) : ℚ) + (3*a + 2*b) = N := by exact_mod_cast this
        linarith
      · rw [if_neg hb, if_neg hb]
    rw [sum_congr rfl h1]
    rw [sum_ite_P (fun b : ℕ => Gq a b ((N:ℚ) - 3*a - 2*b)) (N+1) ((N-3*a)/2+1) (by omega)
      (fun b => 3*a+2*b ≤ N) (fun r _ => by omega)]
    rw [Hq, ← sumPhi]
  · rw [if_neg h3]
    apply sum_eq_zero
    intro b _
    rw [if_neg (by omega)]

lemma sum_even_odd (f : ℕ → ℚ) (K : ℕ) :
    ∑ a ∈ range (2*K), f a = ∑ i ∈ range K, f (2*i) + ∑ i ∈ range K, f (2*i+1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2*(K+1) = 2*K+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      sum_range_succ]
    ring


lemma cR0 (k : ℕ) : ((Rset (6*k+6)).ncard : ℚ) = cq0 k := by
  rw [cR_eq, show (6*k)/3+1 = 2*k+1 by omega, sum_range_succ, sum_even_odd]
  have hE : ∑ i ∈ range k, Hq (6*k) (2*i) + Hq (6*k) (2*k)
      = ∑ i ∈ range (k+1), Phi (2*i) ((6*k:ℚ) - 6*i) ((3*k+1:ℚ) - 3*i) := by
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      unfold Hq
      have h1 : (6*k - 3*(2*i))/2 + 1 + 3*i = 3*k+1 := by omega
      have h2 : (((6*k - 3*(2*i))/2 + 1 : ℕ) : ℚ) + 3*i = 3*k+1 := by exact_mod_cast h1
      rw [show (((6*k - 3*(2*i))/2 + 1 : ℕ) : ℚ) = (3*k+1:ℚ) - 3*i by linarith]
      push_cast
      ring_nf
    · unfold Hq
      have h1 : (6*k - 3*(2*k))/2 + 1 + 3*k = 3*k+1 := by omega
      have h2 : (((6*k - 3*(2*k))/2 + 1 : ℕ) : ℚ) + 3*k = 3*k+1 := by exact_mod_cast h1
      rw [show (((6*k - 3*(2*k))/2 + 1 : ℕ) : ℚ) = (3*k+1:ℚ) - 3*k by linarith]
      push_cast
      ring_nf
  have hO : ∑ i ∈ range k, Hq (6*k) (2*i+1)
      = ∑ i ∈ range k, Phi (2*i+1) ((6*k-3:ℚ) - 6*i) ((3*k+(-1):ℚ) - 3*i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold Hq
    have h1 : (6*k - 3*(2*i+1))/2 + 1 + 3*i + 1 = 3*k+0 := by omega
    have h2 : (((6*k - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) + 3*i + 1 = 3*k+0 := by
      exact_mod_cast h1
    rw [show (((6*k - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) = (3*k+(-1):ℚ) - 3*i by linarith]
    push_cast
    ring_nf
  have key : ∑ i ∈ range k, Hq (6*k) (2*i) + ∑ i ∈ range k, Hq (6*k) (2*i+1)
      + Hq (6*k) (2*k)
      = (∑ i ∈ range k, Hq (6*k) (2*i) + Hq (6*k) (2*k))
        + ∑ i ∈ range k, Hq (6*k) (2*i+1) := by ring
  rw [key, hE, hO, sumPsiE, sumPsiO]
  unfold PsiE PsiO cq0
  push_cast
  ring


lemma cR1 (k : ℕ) : ((Rset (6*k+1+6)).ncard : ℚ) = cq1 k := by
  rw [cR_eq, show (6*k+1)/3+1 = 2*k+1 by omega, sum_range_succ, sum_even_odd]
  have hE : ∑ i ∈ range k, Hq (6*k+1) (2*i) + Hq (6*k+1) (2*k)
      = ∑ i ∈ range (k+1), Phi (2*i) ((6*k+1:ℚ) - 6*i) ((3*k+1:ℚ) - 3*i) := by
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      unfold Hq
      have h1 : (6*k+1 - 3*(2*i))/2 + 1 + 3*i = 3*k+1 := by omega
      have h2 : (((6*k+1 - 3*(2*i))/2 + 1 : ℕ) : ℚ) + 3*i = 3*k+1 := by exact_mod_cast h1
      rw [show (((6*k+1 - 3*(2*i))/2 + 1 : ℕ) : ℚ) = (3*k+1:ℚ) - 3*i by linarith]
      push_cast
      ring_nf
    · unfold Hq
      have h1 : (6*k+1 - 3*(2*k))/2 + 1 + 3*k = 3*k+1 := by omega
      have h2 : (((6*k+1 - 3*(2*k))/2 + 1 : ℕ) : ℚ) + 3*k = 3*k+1 := by exact_mod_cast h1
      rw [show (((6*k+1 - 3*(2*k))/2 + 1 : ℕ) : ℚ) = (3*k+1:ℚ) - 3*k by linarith]
      push_cast
      ring_nf
  have hO : ∑ i ∈ range k, Hq (6*k+1) (2*i+1)
      = ∑ i ∈ range k, Phi (2*i+1) ((6*k+1-3:ℚ) - 6*i) ((3*k+(0):ℚ) - 3*i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold Hq
    have h1 : (6*k+1 - 3*(2*i+1))/2 + 1 + 3*i + 1 = 3*k+1 := by omega
    have h2 : (((6*k+1 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) + 3*i + 1 = 3*k+1 := by
      exact_mod_cast h1
    rw [show (((6*k+1 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) = (3*k+(0):ℚ) - 3*i by linarith]
    push_cast
    ring_nf
  have key : ∑ i ∈ range k, Hq (6*k+1) (2*i) + ∑ i ∈ range k, Hq (6*k+1) (2*i+1)
      + Hq (6*k+1) (2*k)
      = (∑ i ∈ range k, Hq (6*k+1) (2*i) + Hq (6*k+1) (2*k))
        + ∑ i ∈ range k, Hq (6*k+1) (2*i+1) := by ring
  rw [key, hE, hO, sumPsiE, sumPsiO]
  unfold PsiE PsiO cq1
  push_cast
  ring


lemma cR2 (k : ℕ) : ((Rset (6*k+2+6)).ncard : ℚ) = cq2 k := by
  rw [cR_eq, show (6*k+2)/3+1 = 2*k+1 by omega, sum_range_succ, sum_even_odd]
  have hE : ∑ i ∈ range k, Hq (6*k+2) (2*i) + Hq (6*k+2) (2*k)
      = ∑ i ∈ range (k+1), Phi (2*i) ((6*k+2:ℚ) - 6*i) ((3*k+2:ℚ) - 3*i) := by
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      unfold Hq
      have h1 : (6*k+2 - 3*(2*i))/2 + 1 + 3*i = 3*k+2 := by omega
      have h2 : (((6*k+2 - 3*(2*i))/2 + 1 : ℕ) : ℚ) + 3*i = 3*k+2 := by exact_mod_cast h1
      rw [show (((6*k+2 - 3*(2*i))/2 + 1 : ℕ) : ℚ) = (3*k+2:ℚ) - 3*i by linarith]
      push_cast
      ring_nf
    · unfold Hq
      have h1 : (6*k+2 - 3*(2*k))/2 + 1 + 3*k = 3*k+2 := by omega
      have h2 : (((6*k+2 - 3*(2*k))/2 + 1 : ℕ) : ℚ) + 3*k = 3*k+2 := by exact_mod_cast h1
      rw [show (((6*k+2 - 3*(2*k))/2 + 1 : ℕ) : ℚ) = (3*k+2:ℚ) - 3*k by linarith]
      push_cast
      ring_nf
  have hO : ∑ i ∈ range k, Hq (6*k+2) (2*i+1)
      = ∑ i ∈ range k, Phi (2*i+1) ((6*k+2-3:ℚ) - 6*i) ((3*k+(0):ℚ) - 3*i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold Hq
    have h1 : (6*k+2 - 3*(2*i+1))/2 + 1 + 3*i + 1 = 3*k+1 := by omega
    have h2 : (((6*k+2 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) + 3*i + 1 = 3*k+1 := by
      exact_mod_cast h1
    rw [show (((6*k+2 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) = (3*k+(0):ℚ) - 3*i by linarith]
    push_cast
    ring_nf
  have key : ∑ i ∈ range k, Hq (6*k+2) (2*i) + ∑ i ∈ range k, Hq (6*k+2) (2*i+1)
      + Hq (6*k+2) (2*k)
      = (∑ i ∈ range k, Hq (6*k+2) (2*i) + Hq (6*k+2) (2*k))
        + ∑ i ∈ range k, Hq (6*k+2) (2*i+1) := by ring
  rw [key, hE, hO, sumPsiE, sumPsiO]
  unfold PsiE PsiO cq2
  push_cast
  ring


lemma cR3 (k : ℕ) : ((Rset (6*k+3+6)).ncard : ℚ) = cq3 k := by
  rw [cR_eq, show (6*k+3)/3+1 = 2*(k+1) by omega, sum_even_odd]
  have hE : ∑ i ∈ range (k+1), Hq (6*k+3) (2*i)
      = ∑ i ∈ range (k+1), Phi (2*i) ((6*k+3:ℚ) - 6*i) ((3*k+2:ℚ) - 3*i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold Hq
    have h1 : (6*k+3 - 3*(2*i))/2 + 1 + 3*i = 3*k+2 := by omega
    have h2 : (((6*k+3 - 3*(2*i))/2 + 1 : ℕ) : ℚ) + 3*i = 3*k+2 := by exact_mod_cast h1
    rw [show (((6*k+3 - 3*(2*i))/2 + 1 : ℕ) : ℚ) = (3*k+2:ℚ) - 3*i by linarith]
    push_cast
    ring_nf
  have hO : ∑ i ∈ range (k+1), Hq (6*k+3) (2*i+1)
      = ∑ i ∈ range (k+1), Phi (2*i+1) ((6*k+3-3:ℚ) - 6*i) ((3*k+(1):ℚ) - 3*i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold Hq
    have h1 : (6*k+3 - 3*(2*i+1))/2 + 1 + 3*i = 3*k+1 := by omega
    have h2 : (((6*k+3 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) + 3*i = 3*k+1 := by
      exact_mod_cast h1
    rw [show (((6*k+3 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) = (3*k+(1):ℚ) - 3*i by linarith]
    push_cast
    ring_nf
  rw [hE, hO, sumPsiE, sumPsiO]
  unfold PsiE PsiO cq3
  push_cast
  ring


lemma cR4 (k : ℕ) : ((Rset (6*k+4+6)).ncard : ℚ) = cq4 k := by
  rw [cR_eq, show (6*k+4)/3+1 = 2*(k+1) by omega, sum_even_odd]
  have hE : ∑ i ∈ range (k+1), Hq (6*k+4) (2*i)
      = ∑ i ∈ range (k+1), Phi (2*i) ((6*k+4:ℚ) - 6*i) ((3*k+3:ℚ) - 3*i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold Hq
    have h1 : (6*k+4 - 3*(2*i))/2 + 1 + 3*i = 3*k+3 := by omega
    have h2 : (((6*k+4 - 3*(2*i))/2 + 1 : ℕ) : ℚ) + 3*i = 3*k+3 := by exact_mod_cast h1
    rw [show (((6*k+4 - 3*(2*i))/2 + 1 : ℕ) : ℚ) = (3*k+3:ℚ) - 3*i by linarith]
    push_cast
    ring_nf
  have hO : ∑ i ∈ range (k+1), Hq (6*k+4) (2*i+1)
      = ∑ i ∈ range (k+1), Phi (2*i+1) ((6*k+4-3:ℚ) - 6*i) ((3*k+(1):ℚ) - 3*i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold Hq
    have h1 : (6*k+4 - 3*(2*i+1))/2 + 1 + 3*i = 3*k+1 := by omega
    have h2 : (((6*k+4 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) + 3*i = 3*k+1 := by
      exact_mod_cast h1
    rw [show (((6*k+4 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) = (3*k+(1):ℚ) - 3*i by linarith]
    push_cast
    ring_nf
  rw [hE, hO, sumPsiE, sumPsiO]
  unfold PsiE PsiO cq4
  push_cast
  ring


lemma cR5 (k : ℕ) : ((Rset (6*k+5+6)).ncard : ℚ) = cq5 k := by
  rw [cR_eq, show (6*k+5)/3+1 = 2*(k+1) by omega, sum_even_odd]
  have hE : ∑ i ∈ range (k+1), Hq (6*k+5) (2*i)
      = ∑ i ∈ range (k+1), Phi (2*i) ((6*k+5:ℚ) - 6*i) ((3*k+3:ℚ) - 3*i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold Hq
    have h1 : (6*k+5 - 3*(2*i))/2 + 1 + 3*i = 3*k+3 := by omega
    have h2 : (((6*k+5 - 3*(2*i))/2 + 1 : ℕ) : ℚ) + 3*i = 3*k+3 := by exact_mod_cast h1
    rw [show (((6*k+5 - 3*(2*i))/2 + 1 : ℕ) : ℚ) = (3*k+3:ℚ) - 3*i by linarith]
    push_cast
    ring_nf
  have hO : ∑ i ∈ range (k+1), Hq (6*k+5) (2*i+1)
      = ∑ i ∈ range (k+1), Phi (2*i+1) ((6*k+5-3:ℚ) - 6*i) ((3*k+(2):ℚ) - 3*i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold Hq
    have h1 : (6*k+5 - 3*(2*i+1))/2 + 1 + 3*i = 3*k+2 := by omega
    have h2 : (((6*k+5 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) + 3*i = 3*k+2 := by
      exact_mod_cast h1
    rw [show (((6*k+5 - 3*(2*i+1))/2 + 1 : ℕ) : ℚ) = (3*k+(2):ℚ) - 3*i by linarith]
    push_cast
    ring_nf
  rw [hE, hO, sumPsiE, sumPsiO]
  unfold PsiE PsiO cq5
  push_cast
  ring

def dco : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => (-1)
  | 3 => (-8)
  | 4 => (-9)
  | 5 => 6
  | 6 => 23
  | 7 => 16
  | 8 => (-14)
  | 9 => (-32)
  | 10 => (-14)
  | 11 => 16
  | 12 => 23
  | 13 => 6
  | 14 => (-9)
  | 15 => (-8)
  | 16 => (-1)
  | 17 => 2
  | 18 => 1
  | _ => 0

def nco : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 2
  | 7 => 7
  | 8 => 16
  | 9 => 40
  | 10 => 81
  | 11 => 104
  | 12 => 100
  | 13 => 85
  | 14 => 60
  | 15 => 29
  | 16 => 11
  | 17 => 4
  | 18 => 1
  | _ => 0

lemma cv0 : ((Rset 0).ncard : ℤ) = 0 := by
  rw [Rset_small 0 (by norm_num)]; rfl

lemma cv1 : ((Rset 1).ncard : ℤ) = 0 := by
  rw [Rset_small 1 (by norm_num)]; rfl

lemma cv2 : ((Rset 2).ncard : ℤ) = 0 := by
  rw [Rset_small 2 (by norm_num)]; rfl

lemma cv3 : ((Rset 3).ncard : ℤ) = 0 := by
  rw [Rset_small 3 (by norm_num)]; rfl

lemma cv4 : ((Rset 4).ncard : ℤ) = 0 := by
  rw [Rset_small 4 (by norm_num)]; rfl

lemma cv5 : ((Rset 5).ncard : ℤ) = 0 := by
  rw [Rset_small 5 (by norm_num)]; rfl

lemma cv6 : ((Rset 6).ncard : ℤ) = 2 := by
  have h := cR0 0
  have e : (6*0+6 : ℕ) = 6 := by norm_num
  rw [e] at h
  have h2 : ((Rset 6).ncard : ℚ) = 2 := by rw [h]; unfold cq0; norm_num
  exact_mod_cast h2

lemma cv7 : ((Rset 7).ncard : ℤ) = 3 := by
  have h := cR1 0
  have e : (6*0+1+6 : ℕ) = 7 := by norm_num
  rw [e] at h
  have h2 : ((Rset 7).ncard : ℚ) = 3 := by rw [h]; unfold cq1; norm_num
  exact_mod_cast h2

lemma cv8 : ((Rset 8).ncard : ℤ) = 12 := by
  have h := cR2 0
  have e : (6*0+2+6 : ℕ) = 8 := by norm_num
  rw [e] at h
  have h2 : ((Rset 8).ncard : ℚ) = 12 := by rw [h]; unfold cq2; norm_num
  exact_mod_cast h2

lemma cv9 : ((Rset 9).ncard : ℤ) = 35 := by
  have h := cR3 0
  have e : (6*0+3+6 : ℕ) = 9 := by norm_num
  rw [e] at h
  have h2 : ((Rset 9).ncard : ℚ) = 35 := by rw [h]; unfold cq3; norm_num
  exact_mod_cast h2

lemma cv10 : ((Rset 10).ncard : ℤ) = 65 := by
  have h := cR4 0
  have e : (6*0+4+6 : ℕ) = 10 := by norm_num
  rw [e] at h
  have h2 : ((Rset 10).ncard : ℚ) = 65 := by rw [h]; unfold cq4; norm_num
  exact_mod_cast h2

lemma cv11 : ((Rset 11).ncard : ℤ) = 120 := by
  have h := cR5 0
  have e : (6*0+5+6 : ℕ) = 11 := by norm_num
  rw [e] at h
  have h2 : ((Rset 11).ncard : ℚ) = 120 := by rw [h]; unfold cq5; norm_num
  exact_mod_cast h2

lemma cv12 : ((Rset 12).ncard : ℤ) = 249 := by
  have h := cR0 1
  have e : (6*1+6 : ℕ) = 12 := by norm_num
  rw [e] at h
  have h2 : ((Rset 12).ncard : ℚ) = 249 := by rw [h]; unfold cq0; norm_num
  exact_mod_cast h2

lemma cv13 : ((Rset 13).ncard : ℤ) = 369 := by
  have h := cR1 1
  have e : (6*1+1+6 : ℕ) = 13 := by norm_num
  rw [e] at h
  have h2 : ((Rset 13).ncard : ℚ) = 369 := by rw [h]; unfold cq1; norm_num
  exact_mod_cast h2

lemma cv14 : ((Rset 14).ncard : ℤ) = 610 := by
  have h := cR2 1
  have e : (6*1+2+6 : ℕ) = 14 := by norm_num
  rw [e] at h
  have h2 : ((Rset 14).ncard : ℚ) = 610 := by rw [h]; unfold cq2; norm_num
  exact_mod_cast h2

lemma cv15 : ((Rset 15).ncard : ℤ) = 969 := by
  have h := cR3 1
  have e : (6*1+3+6 : ℕ) = 15 := by norm_num
  rw [e] at h
  have h2 : ((Rset 15).ncard : ℚ) = 969 := by rw [h]; unfold cq3; norm_num
  exact_mod_cast h2

lemma cv16 : ((Rset 16).ncard : ℤ) = 1393 := by
  have h := cR4 1
  have e : (6*1+4+6 : ℕ) = 16 := by norm_num
  rw [e] at h
  have h2 : ((Rset 16).ncard : ℚ) = 1393 := by rw [h]; unfold cq4; norm_num
  exact_mod_cast h2

lemma cv17 : ((Rset 17).ncard : ℤ) = 1978 := by
  have h := cR5 1
  have e : (6*1+5+6 : ℕ) = 17 := by norm_num
  rw [e] at h
  have h2 : ((Rset 17).ncard : ℚ) = 1978 := by rw [h]; unfold cq5; norm_num
  exact_mod_cast h2

lemma cv18 : ((Rset 18).ncard : ℤ) = 2923 := by
  have h := cR0 2
  have e : (6*2+6 : ℕ) = 18 := by norm_num
  rw [e] at h
  have h2 : ((Rset 18).ncard : ℚ) = 2923 := by rw [h]; unfold cq0; norm_num
  exact_mod_cast h2

lemma cv19 : ((Rset 19).ncard : ℤ) = 3843 := by
  have h := cR1 2
  have e : (6*2+1+6 : ℕ) = 19 := by norm_num
  rw [e] at h
  have h2 : ((Rset 19).ncard : ℚ) = 3843 := by rw [h]; unfold cq1; norm_num
  exact_mod_cast h2

lemma cv20 : ((Rset 20).ncard : ℤ) = 5250 := by
  have h := cR2 2
  have e : (6*2+2+6 : ℕ) = 20 := by norm_num
  rw [e] at h
  have h2 : ((Rset 20).ncard : ℚ) = 5250 := by rw [h]; unfold cq2; norm_num
  exact_mod_cast h2

lemma cv21 : ((Rset 21).ncard : ℤ) = 7064 := by
  have h := cR3 2
  have e : (6*2+3+6 : ℕ) = 21 := by norm_num
  rw [e] at h
  have h2 : ((Rset 21).ncard : ℚ) = 7064 := by rw [h]; unfold cq3; norm_num
  exact_mod_cast h2

lemma cv22 : ((Rset 22).ncard : ℤ) = 9105 := by
  have h := cR4 2
  have e : (6*2+4+6 : ℕ) = 22 := by norm_num
  rw [e] at h
  have h2 : ((Rset 22).ncard : ℚ) = 9105 := by rw [h]; unfold cq4; norm_num
  exact_mod_cast h2

lemma cv23 : ((Rset 23).ncard : ℤ) = 11649 := by
  have h := cR5 2
  have e : (6*2+5+6 : ℕ) = 23 := by norm_num
  rw [e] at h
  have h2 : ((Rset 23).ncard : ℚ) = 11649 := by rw [h]; unfold cq5; norm_num
  exact_mod_cast h2

lemma recQ0 (k : ℕ) :
    (1:ℚ) * ((Rset (6*(k+3)+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*(k+2)+5+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*(k+2)+4+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*(k+2)+3+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+2)+2+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+2)+1+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+2)+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+1)+5+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+1)+4+6)).ncard : ℚ)
    + (-32:ℚ) * ((Rset (6*(k+1)+3+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+1)+2+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+1)+1+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+1)+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*k+5+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*k+4+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*k+3+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*k+2+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*k+1+6)).ncard : ℚ)
    + (1:ℚ) * ((Rset (6*k+6)).ncard : ℚ) = 0 := by
  rw [cR0 (k+3), cR5 (k+2), cR4 (k+2), cR3 (k+2), cR2 (k+2), cR1 (k+2), cR0 (k+2), cR5 (k+1), cR4 (k+1), cR3 (k+1), cR2 (k+1), cR1 (k+1), cR0 (k+1), cR5 k, cR4 k, cR3 k, cR2 k, cR1 k, cR0 k]
  unfold cq0 cq1 cq2 cq3 cq4 cq5
  push_cast
  ring

lemma recF0 (k : ℕ) :
    ∑ i ∈ range 19, dco i * ((Rset (6*k+0+24 - i)).ncard : ℤ) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 6*k+0+24-0 = 6*(k+3)+6 by omega,
    show 6*k+0+24-1 = 6*(k+2)+5+6 by omega,
    show 6*k+0+24-2 = 6*(k+2)+4+6 by omega,
    show 6*k+0+24-3 = 6*(k+2)+3+6 by omega,
    show 6*k+0+24-4 = 6*(k+2)+2+6 by omega,
    show 6*k+0+24-5 = 6*(k+2)+1+6 by omega,
    show 6*k+0+24-6 = 6*(k+2)+6 by omega,
    show 6*k+0+24-7 = 6*(k+1)+5+6 by omega,
    show 6*k+0+24-8 = 6*(k+1)+4+6 by omega,
    show 6*k+0+24-9 = 6*(k+1)+3+6 by omega,
    show 6*k+0+24-10 = 6*(k+1)+2+6 by omega,
    show 6*k+0+24-11 = 6*(k+1)+1+6 by omega,
    show 6*k+0+24-12 = 6*(k+1)+6 by omega,
    show 6*k+0+24-13 = 6*k+5+6 by omega,
    show 6*k+0+24-14 = 6*k+4+6 by omega,
    show 6*k+0+24-15 = 6*k+3+6 by omega,
    show 6*k+0+24-16 = 6*k+2+6 by omega,
    show 6*k+0+24-17 = 6*k+1+6 by omega,
    show 6*k+0+24-18 = 6*k+6 by omega]
  simp only [dco]
  rw [zero_add]
  have h := recQ0 k
  exact_mod_cast h

lemma recQ1 (k : ℕ) :
    (1:ℚ) * ((Rset (6*(k+3)+1+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*(k+3)+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*(k+2)+5+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*(k+2)+4+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+2)+3+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+2)+2+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+2)+1+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+2)+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+1)+5+6)).ncard : ℚ)
    + (-32:ℚ) * ((Rset (6*(k+1)+4+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+1)+3+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+1)+2+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+1)+1+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+1)+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*k+5+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*k+4+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*k+3+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*k+2+6)).ncard : ℚ)
    + (1:ℚ) * ((Rset (6*k+1+6)).ncard : ℚ) = 0 := by
  rw [cR1 (k+3), cR0 (k+3), cR5 (k+2), cR4 (k+2), cR3 (k+2), cR2 (k+2), cR1 (k+2), cR0 (k+2), cR5 (k+1), cR4 (k+1), cR3 (k+1), cR2 (k+1), cR1 (k+1), cR0 (k+1), cR5 k, cR4 k, cR3 k, cR2 k, cR1 k]
  unfold cq0 cq1 cq2 cq3 cq4 cq5
  push_cast
  ring

lemma recF1 (k : ℕ) :
    ∑ i ∈ range 19, dco i * ((Rset (6*k+1+24 - i)).ncard : ℤ) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 6*k+1+24-0 = 6*(k+3)+1+6 by omega,
    show 6*k+1+24-1 = 6*(k+3)+6 by omega,
    show 6*k+1+24-2 = 6*(k+2)+5+6 by omega,
    show 6*k+1+24-3 = 6*(k+2)+4+6 by omega,
    show 6*k+1+24-4 = 6*(k+2)+3+6 by omega,
    show 6*k+1+24-5 = 6*(k+2)+2+6 by omega,
    show 6*k+1+24-6 = 6*(k+2)+1+6 by omega,
    show 6*k+1+24-7 = 6*(k+2)+6 by omega,
    show 6*k+1+24-8 = 6*(k+1)+5+6 by omega,
    show 6*k+1+24-9 = 6*(k+1)+4+6 by omega,
    show 6*k+1+24-10 = 6*(k+1)+3+6 by omega,
    show 6*k+1+24-11 = 6*(k+1)+2+6 by omega,
    show 6*k+1+24-12 = 6*(k+1)+1+6 by omega,
    show 6*k+1+24-13 = 6*(k+1)+6 by omega,
    show 6*k+1+24-14 = 6*k+5+6 by omega,
    show 6*k+1+24-15 = 6*k+4+6 by omega,
    show 6*k+1+24-16 = 6*k+3+6 by omega,
    show 6*k+1+24-17 = 6*k+2+6 by omega,
    show 6*k+1+24-18 = 6*k+1+6 by omega]
  simp only [dco]
  rw [zero_add]
  have h := recQ1 k
  exact_mod_cast h

lemma recQ2 (k : ℕ) :
    (1:ℚ) * ((Rset (6*(k+3)+2+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*(k+3)+1+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*(k+3)+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*(k+2)+5+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+2)+4+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+2)+3+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+2)+2+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+2)+1+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+2)+6)).ncard : ℚ)
    + (-32:ℚ) * ((Rset (6*(k+1)+5+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+1)+4+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+1)+3+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+1)+2+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+1)+1+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+1)+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*k+5+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*k+4+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*k+3+6)).ncard : ℚ)
    + (1:ℚ) * ((Rset (6*k+2+6)).ncard : ℚ) = 0 := by
  rw [cR2 (k+3), cR1 (k+3), cR0 (k+3), cR5 (k+2), cR4 (k+2), cR3 (k+2), cR2 (k+2), cR1 (k+2), cR0 (k+2), cR5 (k+1), cR4 (k+1), cR3 (k+1), cR2 (k+1), cR1 (k+1), cR0 (k+1), cR5 k, cR4 k, cR3 k, cR2 k]
  unfold cq0 cq1 cq2 cq3 cq4 cq5
  push_cast
  ring

lemma recF2 (k : ℕ) :
    ∑ i ∈ range 19, dco i * ((Rset (6*k+2+24 - i)).ncard : ℤ) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 6*k+2+24-0 = 6*(k+3)+2+6 by omega,
    show 6*k+2+24-1 = 6*(k+3)+1+6 by omega,
    show 6*k+2+24-2 = 6*(k+3)+6 by omega,
    show 6*k+2+24-3 = 6*(k+2)+5+6 by omega,
    show 6*k+2+24-4 = 6*(k+2)+4+6 by omega,
    show 6*k+2+24-5 = 6*(k+2)+3+6 by omega,
    show 6*k+2+24-6 = 6*(k+2)+2+6 by omega,
    show 6*k+2+24-7 = 6*(k+2)+1+6 by omega,
    show 6*k+2+24-8 = 6*(k+2)+6 by omega,
    show 6*k+2+24-9 = 6*(k+1)+5+6 by omega,
    show 6*k+2+24-10 = 6*(k+1)+4+6 by omega,
    show 6*k+2+24-11 = 6*(k+1)+3+6 by omega,
    show 6*k+2+24-12 = 6*(k+1)+2+6 by omega,
    show 6*k+2+24-13 = 6*(k+1)+1+6 by omega,
    show 6*k+2+24-14 = 6*(k+1)+6 by omega,
    show 6*k+2+24-15 = 6*k+5+6 by omega,
    show 6*k+2+24-16 = 6*k+4+6 by omega,
    show 6*k+2+24-17 = 6*k+3+6 by omega,
    show 6*k+2+24-18 = 6*k+2+6 by omega]
  simp only [dco]
  rw [zero_add]
  have h := recQ2 k
  exact_mod_cast h

lemma recQ3 (k : ℕ) :
    (1:ℚ) * ((Rset (6*(k+3)+3+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*(k+3)+2+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*(k+3)+1+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*(k+3)+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+2)+5+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+2)+4+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+2)+3+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+2)+2+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+2)+1+6)).ncard : ℚ)
    + (-32:ℚ) * ((Rset (6*(k+2)+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+1)+5+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+1)+4+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+1)+3+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+1)+2+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+1)+1+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*(k+1)+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*k+5+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*k+4+6)).ncard : ℚ)
    + (1:ℚ) * ((Rset (6*k+3+6)).ncard : ℚ) = 0 := by
  rw [cR3 (k+3), cR2 (k+3), cR1 (k+3), cR0 (k+3), cR5 (k+2), cR4 (k+2), cR3 (k+2), cR2 (k+2), cR1 (k+2), cR0 (k+2), cR5 (k+1), cR4 (k+1), cR3 (k+1), cR2 (k+1), cR1 (k+1), cR0 (k+1), cR5 k, cR4 k, cR3 k]
  unfold cq0 cq1 cq2 cq3 cq4 cq5
  push_cast
  ring

lemma recF3 (k : ℕ) :
    ∑ i ∈ range 19, dco i * ((Rset (6*k+3+24 - i)).ncard : ℤ) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 6*k+3+24-0 = 6*(k+3)+3+6 by omega,
    show 6*k+3+24-1 = 6*(k+3)+2+6 by omega,
    show 6*k+3+24-2 = 6*(k+3)+1+6 by omega,
    show 6*k+3+24-3 = 6*(k+3)+6 by omega,
    show 6*k+3+24-4 = 6*(k+2)+5+6 by omega,
    show 6*k+3+24-5 = 6*(k+2)+4+6 by omega,
    show 6*k+3+24-6 = 6*(k+2)+3+6 by omega,
    show 6*k+3+24-7 = 6*(k+2)+2+6 by omega,
    show 6*k+3+24-8 = 6*(k+2)+1+6 by omega,
    show 6*k+3+24-9 = 6*(k+2)+6 by omega,
    show 6*k+3+24-10 = 6*(k+1)+5+6 by omega,
    show 6*k+3+24-11 = 6*(k+1)+4+6 by omega,
    show 6*k+3+24-12 = 6*(k+1)+3+6 by omega,
    show 6*k+3+24-13 = 6*(k+1)+2+6 by omega,
    show 6*k+3+24-14 = 6*(k+1)+1+6 by omega,
    show 6*k+3+24-15 = 6*(k+1)+6 by omega,
    show 6*k+3+24-16 = 6*k+5+6 by omega,
    show 6*k+3+24-17 = 6*k+4+6 by omega,
    show 6*k+3+24-18 = 6*k+3+6 by omega]
  simp only [dco]
  rw [zero_add]
  have h := recQ3 k
  exact_mod_cast h

lemma recQ4 (k : ℕ) :
    (1:ℚ) * ((Rset (6*(k+3)+4+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*(k+3)+3+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*(k+3)+2+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*(k+3)+1+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+3)+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+2)+5+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+2)+4+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+2)+3+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+2)+2+6)).ncard : ℚ)
    + (-32:ℚ) * ((Rset (6*(k+2)+1+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+2)+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+1)+5+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+1)+4+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+1)+3+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+1)+2+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*(k+1)+1+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*(k+1)+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*k+5+6)).ncard : ℚ)
    + (1:ℚ) * ((Rset (6*k+4+6)).ncard : ℚ) = 0 := by
  rw [cR4 (k+3), cR3 (k+3), cR2 (k+3), cR1 (k+3), cR0 (k+3), cR5 (k+2), cR4 (k+2), cR3 (k+2), cR2 (k+2), cR1 (k+2), cR0 (k+2), cR5 (k+1), cR4 (k+1), cR3 (k+1), cR2 (k+1), cR1 (k+1), cR0 (k+1), cR5 k, cR4 k]
  unfold cq0 cq1 cq2 cq3 cq4 cq5
  push_cast
  ring

lemma recF4 (k : ℕ) :
    ∑ i ∈ range 19, dco i * ((Rset (6*k+4+24 - i)).ncard : ℤ) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 6*k+4+24-0 = 6*(k+3)+4+6 by omega,
    show 6*k+4+24-1 = 6*(k+3)+3+6 by omega,
    show 6*k+4+24-2 = 6*(k+3)+2+6 by omega,
    show 6*k+4+24-3 = 6*(k+3)+1+6 by omega,
    show 6*k+4+24-4 = 6*(k+3)+6 by omega,
    show 6*k+4+24-5 = 6*(k+2)+5+6 by omega,
    show 6*k+4+24-6 = 6*(k+2)+4+6 by omega,
    show 6*k+4+24-7 = 6*(k+2)+3+6 by omega,
    show 6*k+4+24-8 = 6*(k+2)+2+6 by omega,
    show 6*k+4+24-9 = 6*(k+2)+1+6 by omega,
    show 6*k+4+24-10 = 6*(k+2)+6 by omega,
    show 6*k+4+24-11 = 6*(k+1)+5+6 by omega,
    show 6*k+4+24-12 = 6*(k+1)+4+6 by omega,
    show 6*k+4+24-13 = 6*(k+1)+3+6 by omega,
    show 6*k+4+24-14 = 6*(k+1)+2+6 by omega,
    show 6*k+4+24-15 = 6*(k+1)+1+6 by omega,
    show 6*k+4+24-16 = 6*(k+1)+6 by omega,
    show 6*k+4+24-17 = 6*k+5+6 by omega,
    show 6*k+4+24-18 = 6*k+4+6 by omega]
  simp only [dco]
  rw [zero_add]
  have h := recQ4 k
  exact_mod_cast h

lemma recQ5 (k : ℕ) :
    (1:ℚ) * ((Rset (6*(k+3)+5+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*(k+3)+4+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*(k+3)+3+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*(k+3)+2+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+3)+1+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+3)+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+2)+5+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+2)+4+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+2)+3+6)).ncard : ℚ)
    + (-32:ℚ) * ((Rset (6*(k+2)+2+6)).ncard : ℚ)
    + (-14:ℚ) * ((Rset (6*(k+2)+1+6)).ncard : ℚ)
    + (16:ℚ) * ((Rset (6*(k+2)+6)).ncard : ℚ)
    + (23:ℚ) * ((Rset (6*(k+1)+5+6)).ncard : ℚ)
    + (6:ℚ) * ((Rset (6*(k+1)+4+6)).ncard : ℚ)
    + (-9:ℚ) * ((Rset (6*(k+1)+3+6)).ncard : ℚ)
    + (-8:ℚ) * ((Rset (6*(k+1)+2+6)).ncard : ℚ)
    + (-1:ℚ) * ((Rset (6*(k+1)+1+6)).ncard : ℚ)
    + (2:ℚ) * ((Rset (6*(k+1)+6)).ncard : ℚ)
    + (1:ℚ) * ((Rset (6*k+5+6)).ncard : ℚ) = 0 := by
  rw [cR5 (k+3), cR4 (k+3), cR3 (k+3), cR2 (k+3), cR1 (k+3), cR0 (k+3), cR5 (k+2), cR4 (k+2), cR3 (k+2), cR2 (k+2), cR1 (k+2), cR0 (k+2), cR5 (k+1), cR4 (k+1), cR3 (k+1), cR2 (k+1), cR1 (k+1), cR0 (k+1), cR5 k]
  unfold cq0 cq1 cq2 cq3 cq4 cq5
  push_cast
  ring

lemma recF5 (k : ℕ) :
    ∑ i ∈ range 19, dco i * ((Rset (6*k+5+24 - i)).ncard : ℤ) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show 6*k+5+24-0 = 6*(k+3)+5+6 by omega,
    show 6*k+5+24-1 = 6*(k+3)+4+6 by omega,
    show 6*k+5+24-2 = 6*(k+3)+3+6 by omega,
    show 6*k+5+24-3 = 6*(k+3)+2+6 by omega,
    show 6*k+5+24-4 = 6*(k+3)+1+6 by omega,
    show 6*k+5+24-5 = 6*(k+3)+6 by omega,
    show 6*k+5+24-6 = 6*(k+2)+5+6 by omega,
    show 6*k+5+24-7 = 6*(k+2)+4+6 by omega,
    show 6*k+5+24-8 = 6*(k+2)+3+6 by omega,
    show 6*k+5+24-9 = 6*(k+2)+2+6 by omega,
    show 6*k+5+24-10 = 6*(k+2)+1+6 by omega,
    show 6*k+5+24-11 = 6*(k+2)+6 by omega,
    show 6*k+5+24-12 = 6*(k+1)+5+6 by omega,
    show 6*k+5+24-13 = 6*(k+1)+4+6 by omega,
    show 6*k+5+24-14 = 6*(k+1)+3+6 by omega,
    show 6*k+5+24-15 = 6*(k+1)+2+6 by omega,
    show 6*k+5+24-16 = 6*(k+1)+1+6 by omega,
    show 6*k+5+24-17 = 6*(k+1)+6 by omega,
    show 6*k+5+24-18 = 6*k+5+6 by omega]
  simp only [dco]
  rw [zero_add]
  have h := recQ5 k
  exact_mod_cast h

def cvf : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 2
  | 7 => 3
  | 8 => 12
  | 9 => 35
  | 10 => 65
  | 11 => 120
  | 12 => 249
  | 13 => 369
  | 14 => 610
  | 15 => 969
  | 16 => 1393
  | 17 => 1978
  | 18 => 2923
  | 19 => 3843
  | 20 => 5250
  | 21 => 7064
  | 22 => 9105
  | 23 => 11649
  | _ => 0

lemma cv_all : ∀ m, m < 24 → ((Rset m).ncard : ℤ) = cvf m := by
  intro m hm
  interval_cases m
  · exact cv0
  · exact cv1
  · exact cv2
  · exact cv3
  · exact cv4
  · exact cv5
  · exact cv6
  · exact cv7
  · exact cv8
  · exact cv9
  · exact cv10
  · exact cv11
  · exact cv12
  · exact cv13
  · exact cv14
  · exact cv15
  · exact cv16
  · exact cv17
  · exact cv18
  · exact cv19
  · exact cv20
  · exact cv21
  · exact cv22
  · exact cv23

set_option maxRecDepth 100000 in
lemma small_all : ∀ n, n < 24 → (∑ i ∈ range 19, if i ≤ n then dco i * cvf (n - i) else 0)
    = if n < 19 then nco n else 0 := by
  decide


open PowerSeries

lemma coeff_mul_poly (f d : ℕ → ℤ) (m n : ℕ) :
    coeff n (PowerSeries.mk f * ∑ i ∈ range m, C (d i) * X^i)
      = ∑ i ∈ range m, if i ≤ n then d i * f (n - i) else 0 := by
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show PowerSeries.mk f * (C (d i) * X^i) = C (d i) * (PowerSeries.mk f * X^i) by ring,
    coeff_C_mul,
    coeff_mul_X_pow', coeff_mk]
  split_ifs <;> simp

lemma coeff_poly (d : ℕ → ℤ) (m n : ℕ) :
    coeff n (∑ i ∈ range m, C (d i) * X^i : PowerSeries ℤ) = if n < m then d n else 0 := by
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [mem_range]

lemma hD : ((1:PowerSeries ℤ)-X)^6*(1+X)^4*(1+X+X^2)^4 = ∑ i ∈ range 19, C (dco i) * X^i := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, dco, map_neg, map_ofNat, map_one,
    map_zero]
  ring

lemma hN : (X:PowerSeries ℤ)^6 * (2 + 7*X + 16*X^2 + 40*X^3 + 81*X^4 + 104*X^5 + 100*X^6 + 85*X^7
    + 60*X^8 + 29*X^9 + 11*X^10 + 4*X^11 + X^12) = ∑ i ∈ range 19, C (nco i) * X^i := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, nco, map_neg, map_ofNat, map_one,
    map_zero]
  ring

theorem final : (PowerSeries.mk fun n : ℕ => ((Rset n).ncard : ℤ)) *
    ((1-(X:PowerSeries ℤ))^6*(1+X)^4*(1+X+X^2)^4) = X^6 * (2 + 7*X + 16*X^2 + 40*X^3 + 81*X^4
    + 104*X^5 + 100*X^6 + 85*X^7 + 60*X^8 + 29*X^9 + 11*X^10 + 4*X^11 + X^12) := by
  rw [hD, hN]
  ext n
  rw [coeff_mul_poly, coeff_poly]
  rcases Nat.lt_or_ge n 24 with h | h
  · have hc : ∀ i ∈ range 19, (if i ≤ n then dco i * ((Rset (n-i)).ncard : ℤ) else 0)
        = if i ≤ n then dco i * cvf (n-i) else 0 := by
      intro i _
      rw [cv_all (n-i) (by omega)]
    rw [Finset.sum_congr rfl hc]
    exact small_all n h
  · obtain ⟨k, ρ, hρ, rfl⟩ : ∃ k ρ, ρ < 6 ∧ n = 6*k+ρ+24 :=
      ⟨(n-24)/6, (n-24)%6, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [if_neg (by omega)]
    have hi : ∀ i ∈ range 19, (if i ≤ 6*k+ρ+24 then dco i * ((Rset (6*k+ρ+24-i)).ncard : ℤ) else 0)
        = dco i * ((Rset (6*k+ρ+24-i)).ncard : ℤ) := by
      intro i hi
      rw [mem_range] at hi
      rw [if_pos (by omega)]
    rw [Finset.sum_congr rfl hi]
    interval_cases ρ
    · exact recF0 k
    · exact recF1 k
    · exact recF2 k
    · exact recF3 k
    · exact recF4 k
    · exact recF5 k

end A52

theorem OMA.solution : OMA.R_oeis_a052281_R1.H1 := by
  unfold OMA.R_oeis_a052281_R1.H1
  intro R X
  exact A52.final
