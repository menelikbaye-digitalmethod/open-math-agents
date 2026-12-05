import OMAStatements.S_oeis_a073645
import Mathlib

namespace OMA.S_oeis_a073645

def E (l : List ℕ) : List ℕ := l.flatMap (fun x => List.range' 1 x)

def B : ℕ → List ℕ
  | 0 => [3]
  | k + 1 => List.replicate (k + 1) 1 ++ 2 :: B k

def V : ℕ → List ℕ
  | 0 => []
  | K + 1 => V K ++ B K

def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + (m + 1)

def tet : ℕ → ℕ
  | 0 => 0
  | k + 1 => tet k + tri (k + 1)

lemma E_append (l l' : List ℕ) : E (l ++ l') = E l ++ E l' := by simp [E]

lemma E_replicate (m : ℕ) : E (List.replicate m 1) = List.replicate m 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, show (1 :: List.replicate m 1) = [1] ++ List.replicate m 1 from rfl,
      E_append, ih]
    rfl

lemma E_B (k : ℕ) : E (B k) = B (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show E (List.replicate (k + 1) 1 ++ ([2] ++ B k)) = List.replicate (k + 2) 1 ++ 2 :: B (k + 1)
    rw [E_append, E_append, E_replicate, ih, List.replicate_succ' (n := k + 1),
      show E [2] = [1, 2] from rfl]
    simp

lemma EV (K : ℕ) : 3 :: E (V K) = V (K + 1) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show 3 :: E (V K ++ B K) = V (K + 1) ++ B (K + 1)
    rw [E_append, E_B, ← ih]
    rfl

lemma tri_pos (k : ℕ) : 1 ≤ tri (k + 1) := by
  show 1 ≤ tri k + (k + 1)
  omega

lemma len_B (k : ℕ) : (B k).length = tri (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : tri (k + 2) = tri (k + 1) + (k + 2) := rfl
    simp only [B, List.length_append, List.length_replicate, List.length_cons, ih, this]
    omega

lemma len_V (K : ℕ) : (V K).length = tet K := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [V, List.length_append, ih, len_B, tet]

lemma tet_ge (K : ℕ) : K ≤ tet K := by
  induction K with
  | zero => exact le_rfl
  | succ K ih =>
    have := tri_pos K
    show K + 1 ≤ tet K + tri (K + 1)
    omega

lemma tri_strict : StrictMono tri :=
  strictMono_nat_of_lt_succ (fun m => by show tri m < tri m + (m + 1); omega)

lemma tet_strict : StrictMono tet :=
  strictMono_nat_of_lt_succ (fun k => by
    have := tri_pos k
    show tet k < tet k + tri (k + 1)
    omega)

lemma len_E (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ (E l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    have e : E (x :: l) = List.range' 1 x ++ E l := rfl
    rw [e, List.length_append, List.length_range', List.length_cons]
    omega

lemma V_pos (K : ℕ) : ∀ x ∈ V K, 1 ≤ x := by
  cases K with
  | zero => simp [V]
  | succ K =>
    rw [← EV]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · norm_num
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hx
      exact (List.mem_range'_1.mp hy).1

lemma key (K t j : ℕ) (hjt : j ≤ t) (hj : j < (V K).length) :
    (2 :: 3 :: E ((V K).take t)).getD (j + 1) 0 = (V K).getD j 0 := by
  have h1 : j < (3 :: E ((V K).take t)).length := by
    have := len_E ((V K).take t) (fun x hx => V_pos K x (List.mem_of_mem_take hx))
    simp only [List.length_cons, List.length_take] at this ⊢
    omega
  have h2 : (3 :: E ((V K).take t)) ++ E ((V K).drop t) = V K ++ B K := by
    rw [List.cons_append, ← E_append, List.take_append_drop, EV]
    rfl
  rw [List.getD_cons_succ, ← List.getD_append _ (E ((V K).drop t)) 0 j h1, h2,
    List.getD_append _ _ _ _ hj]

lemma v_eq (K : ℕ) : ∀ j, j ≤ (V K).length → gen j = 2 :: 3 :: E ((V K).take j) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hj' : j < (V K).length := hj
    have e : (V K).take (j + 1) = (V K).take j ++ [(V K).getD j 0] := by
      rw [List.take_add_one, List.getD_eq_getElem _ _ hj', List.getElem?_eq_getElem hj']
      rfl
    rw [gen, ih (by omega), key K j j le_rfl hj', e, E_append]
    simp [E]

lemma a_eq (j : ℕ) : a (j + 2) = (V (j + 2)).getD j 0 := by
  have hl : j + 2 ≤ (V (j + 2)).length := by rw [len_V]; exact tet_ge _
  show (gen (j + 2)).getD (j + 2 - 1) 0 = _
  rw [v_eq (j + 2) (j + 2) hl, show j + 2 - 1 = j + 1 from rfl,
    key (j + 2) (j + 2) j (by omega) (by omega)]

lemma V_split (k : ℕ) : ∀ K, k < K → ∃ r, V K = V k ++ B k ++ r := by
  intro K hK
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hK with h | h
    · obtain ⟨r, hr⟩ := ih h
      refine ⟨r ++ B K, ?_⟩
      show V K ++ B K = _
      rw [hr]
      simp
    · subst h
      exact ⟨[], by simp [V]⟩

lemma block (j : ℕ) : ∃ k, tet k ≤ j ∧ j < tet (k + 1) := by
  induction j with
  | zero => exact ⟨0, le_rfl, by decide⟩
  | succ j ih =>
    obtain ⟨k, h1, h2⟩ := ih
    by_cases h : j + 1 < tet (k + 1)
    · exact ⟨k, by omega, h⟩
    · refine ⟨k + 1, by omega, ?_⟩
      have := tri_pos (k + 1)
      show j + 1 < tet (k + 1) + tri (k + 1 + 1)
      omega

def Spec (d x : ℕ) : Prop :=
  (d = 0 → x = 3) ∧ (0 < d → (∃ m, d = tri m) → x = 2) ∧ (0 < d → (¬ ∃ m, d = tri m) → x = 1)

lemma not_tri (j d : ℕ) (h1 : tri j < d) (h2 : d < tri (j + 1)) : ¬ ∃ m, d = tri m := by
  rintro ⟨m, rfl⟩
  have a1 := tri_strict.lt_iff_lt.mp h1
  have a2 := tri_strict.lt_iff_lt.mp h2
  omega

lemma Bget : ∀ k e d, e + d + 1 = tri (k + 1) → Spec d ((B k).getD e 0) := by
  intro k
  induction k with
  | zero =>
    intro e d h
    have h' : e + d + 1 = 1 := h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ d = 0 := by omega
    exact ⟨fun _ => rfl, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩
  | succ k ih =>
    intro e d h
    have ht : tri (k + 2) = tri (k + 1) + (k + 2) := rfl
    have hp := tri_pos k
    rw [ht] at h
    show Spec d ((List.replicate (k + 1) 1 ++ 2 :: B k).getD e 0)
    rcases lt_trichotomy e (k + 1) with he | he | he
    · rw [List.getD_append _ _ _ _ (by simpa using he)]
      have h1 : (List.replicate (k + 1) 1).getD e 0 = 1 := by
        rw [List.getD_eq_getElem _ _ (by simpa using he)]
        simp
      rw [h1]
      have nt := not_tri (k + 1) d (by omega) (by rw [ht]; omega)
      exact ⟨fun h0 => by omega, fun _ hm => absurd hm nt, fun _ _ => rfl⟩
    · rw [List.getD_append_right _ _ _ _ (by simp [he])]
      have h1 : e - (List.replicate (k + 1) 1).length = 0 := by simp [he]
      rw [h1]
      show Spec d 2
      exact ⟨fun h0 => by omega, fun _ _ => rfl, fun _ hm => absurd ⟨k + 1, by omega⟩ hm⟩
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      have h1 : e - (List.replicate (k + 1) 1).length = (e - (k + 2)) + 1 := by simp; omega
      rw [h1, List.getD_cons_succ]
      exact ih (e - (k + 2)) d (by omega)

lemma two_tri (m : ℕ) : 2 * tri m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have : tri (m + 1) = tri m + (m + 1) := rfl
    rw [this]
    nlinarith [ih]

lemma six_tet (k : ℕ) : 6 + 2 * k + 3 * k ^ 2 + k ^ 3 = 6 * (1 + tet k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := two_tri (k + 1)
    have : tet (k + 1) = tet k + tri (k + 1) := rfl
    rw [this]
    nlinarith [ih, h]

lemma tri_q (m : ℕ) : (m : ℚ) * (m + 1) / 2 = (tri m : ℚ) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (two_tri m)
  push_cast at h
  linarith

lemma P_q (k : ℕ) : P k = ((1 + tet k : ℕ) : ℚ) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (six_tet k)
  unfold P
  push_cast at h ⊢
  linarith

lemma core (j : ℕ) : ∃ k, tet k ≤ j ∧ j < tet (k + 1) ∧ Spec (tet (k + 1) - 1 - j) (a (j + 2)) := by
  obtain ⟨k, hk1, hk2⟩ := block j
  have hkK : k < j + 2 := by
    have := tet_ge k
    omega
  obtain ⟨r, hr⟩ := V_split k (j + 2) hkK
  have hk3 : tet (k + 1) = tet k + tri (k + 1) := rfl
  have ha : a (j + 2) = (B k).getD (j - tet k) 0 := by
    rw [a_eq, hr, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [len_V]; exact hk1),
      len_V, List.getD_append _ _ _ _ (by rw [len_B]; omega)]
  refine ⟨k, hk1, hk2, ?_⟩
  rw [ha]
  exact Bget k _ _ (by omega)

lemma uniq (j k c : ℕ) (hk1 : tet k ≤ j) (hk2 : j < tet (k + 1)) (h1 : tet c ≤ j)
    (h2 : j < tet (c + 1)) : c = k := by
  have a1 : c < k + 1 := tet_strict.lt_iff_lt.mp (by omega)
  have a2 : k < c + 1 := tet_strict.lt_iff_lt.mp (by omega)
  omega

lemma clause3 (j : ℕ) (hc : ∃ c : ℕ, j + 2 = 1 + tet c) : a (j + 2) = 3 := by
  obtain ⟨k, hk1, hk2, s1, s2, s3⟩ := core j
  have hk3 : tet (k + 1) = tet k + tri (k + 1) := rfl
  obtain ⟨c, hc⟩ := hc
  cases c with
  | zero =>
    have : tet 0 = 0 := rfl
    omega
  | succ c =>
    have hc3 : tet (c + 1) = tet c + tri (c + 1) := rfl
    have hp := tri_pos c
    have hck : c = k := uniq j k c hk1 hk2 (by omega) (by omega)
    subst hck
    exact s1 (by omega)

lemma clause2 (j : ℕ) (hc : ∃ c m : ℕ, 1 + tet c < j + 2 ∧ j + 2 < 1 + tet (c + 1) ∧
    1 + tet (c + 1) = j + 2 + tri m) : a (j + 2) = 2 := by
  obtain ⟨k, hk1, hk2, s1, s2, s3⟩ := core j
  obtain ⟨c, m, hc2, hc3, hc4⟩ := hc
  have hck : c = k := uniq j k c hk1 hk2 (by omega) (by omega)
  subst hck
  exact s2 (by omega) ⟨m, by omega⟩

lemma clause1 (j : ℕ) (n1 : ¬ ∃ c : ℕ, j + 2 = 1 + tet c)
    (n2 : ¬ ∃ c m : ℕ, 1 + tet c < j + 2 ∧ j + 2 < 1 + tet (c + 1) ∧
      1 + tet (c + 1) = j + 2 + tri m) : a (j + 2) = 1 := by
  obtain ⟨k, hk1, hk2, s1, s2, s3⟩ := core j
  have hd : 0 < tet (k + 1) - 1 - j := by
    by_contra h0
    exact n1 ⟨k + 1, by omega⟩
  refine s3 hd ?_
  rintro ⟨m, hm⟩
  exact n2 ⟨k, m, by omega, by omega, by omega⟩

lemma caseTwo_iff (j : ℕ) : caseTwo (j + 2) ↔ ∃ c m : ℕ, 1 + tet c < j + 2 ∧
    j + 2 < 1 + tet (c + 1) ∧ 1 + tet (c + 1) = j + 2 + tri m := by
  constructor
  · rintro ⟨k, hk, h1, h2, m, h3⟩
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    rw [show c + 1 - 1 = c from rfl, P_q] at h1
    rw [P_q] at h2 h3
    rw [tri_q] at h3
    refine ⟨c, m, by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
    have h4 : ((1 + tet (c + 1) : ℕ) : ℚ) = ((j + 2 + tri m : ℕ) : ℚ) := by
      push_cast at h3 ⊢
      linarith
    exact_mod_cast h4
  · rintro ⟨c, m, h1, h2, h3⟩
    refine ⟨c + 1, by omega, ?_, ?_, m, ?_⟩
    · rw [show c + 1 - 1 = c from rfl, P_q]
      exact_mod_cast h1
    · rw [P_q]
      exact_mod_cast h2
    · rw [P_q, tri_q]
      have h4 : ((1 + tet (c + 1) : ℕ) : ℚ) = ((j + 2 + tri m : ℕ) : ℚ) := by exact_mod_cast h3
      push_cast at h4 ⊢
      linarith

lemma P_iff (j : ℕ) : (∃ k : ℕ, ((j + 2 : ℕ) : ℚ) = P k) ↔ ∃ c : ℕ, j + 2 = 1 + tet c := by
  constructor
  · rintro ⟨k, hk⟩
    rw [P_q] at hk
    exact ⟨k, by exact_mod_cast hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [P_q]
    exact_mod_cast hk

end OMA.S_oeis_a073645

open OMA.S_oeis_a073645 in
theorem OMA.solution : type_of% @OMA.S_oeis_a073645.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn h
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    exact clause3 j ((P_iff j).mp h)
  · intro n hn h
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    exact clause2 j ((caseTwo_iff j).mp h)
  · intro n hn h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    exact clause1 j (fun h => h1 ((P_iff j).mpr h)) (fun h => h2 ((caseTwo_iff j).mpr h))
