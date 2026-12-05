import OMAStatements.S_oeis_a368671

-- Problem: A368671: position of n in the Davis-Entringer-Graham-Simmons permutation P.
-- Upstream: statements/oeis-a368671.lean (declaration OMA.S_oeis_a368671.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P368671
open OMA.S_oeis_a368671

/-- Block m read outwards from the centre of P. -/
def C (m : ℕ) : List ℕ := if Even m then (B m).reverse else B m

lemma C_zero : C 0 = [1] := by simp [C, B]

lemma C_succ (m : ℕ) :
    C (m + 1) = (C m).map (fun x => 2 * x) ++ (C m).map (fun x => 2 * x + 1) := by
  by_cases h : Even m
  · have h' : ¬ Even (m + 1) := by rw [Nat.even_add_one]; simpa using h
    simp [C, B, h, h']
  · have h' : Even (m + 1) := by rw [Nat.even_add_one]; exact h
    simp [C, B, h, h']

lemma C_length (m : ℕ) : (C m).length = 2 ^ m := by
  induction m with
  | zero => simp [C_zero]
  | succ m ih => rw [C_succ, List.length_append, List.length_map, List.length_map, ih]; ring

lemma B_length (m : ℕ) : (B m).length = 2 ^ m := by
  have h := C_length m
  unfold C at h
  split at h
  · simpa using h
  · exact h

lemma C_odd (t : ℕ) : C (2 * t + 1) = B (2 * t + 1) :=
  if_neg (Nat.not_even_iff_odd.mpr ⟨t, rfl⟩)

lemma C_even (t : ℕ) : C (2 * t + 2) = (B (2 * t + 2)).reverse :=
  if_pos ⟨t + 1, by omega⟩

def E (n : ℕ) : ℕ := BCR n / 2

lemma E_one : E 1 = 0 := by
  simp [E, BCR]

lemma E_rec (m v b : ℕ) (hv : 2 ^ m ≤ v) (hv2 : v < 2 ^ (m + 1)) (hb : b < 2) :
    E (2 * v + b) = E v + (1 - b) * 2 ^ m := by
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  have hv0 : v ≠ 0 := by omega
  have hd : Nat.digits 2 (2 * v + b) = b :: Nat.digits 2 v := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    congr 1
    · omega
    · congr 1; omega
  have hlen : (Nat.digits 2 v).length = m + 1 := by
    rw [Nat.length_digits 2 v (by norm_num) hv0, Nat.log_eq_of_pow_le_of_lt_pow hv hv2]
  unfold E BCR
  rw [if_neg (by omega), if_neg hv0, hd]
  simp only [List.map_cons, List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton,
    List.length_reverse, List.length_map, hlen]
  generalize Nat.ofDigits 2 (List.map (fun d => 1 - d) (Nat.digits 2 v)).reverse = X
  rw [pow_succ]
  generalize 2 ^ m = p
  interval_cases b
  · simp only [Nat.sub_zero, mul_one, one_mul]; omega
  · simp

lemma S2 : ∀ m n : ℕ, 2 ^ m ≤ n → n < 2 ^ (m + 1) →
    E n < 2 ^ m ∧ (C m)[2 ^ m - 1 - E n]? = some n := by
  intro m
  induction m with
  | zero =>
    intro n h1 h2
    have : n = 1 := by simp at h1 h2; omega
    subst this
    simp [E_one, C_zero]
  | succ m ih =>
    intro n h1 h2
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hp2 : 2 ^ (m + 1 + 1) = 2 * (2 * 2 ^ m) := by ring
    obtain ⟨he, hg⟩ := ih (n / 2) (by omega) (by omega)
    have hb : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hr := E_rec m (n / 2) (n % 2) (by omega) (by omega) hb
    rw [show 2 * (n / 2) + n % 2 = n by omega] at hr
    have hlen : ((C m).map (fun x => 2 * x)).length = 2 ^ m := by
      rw [List.length_map, C_length]
    rw [C_succ]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · rw [h0] at hr
      have hr' : E n = E (n / 2) + 2 ^ m := by simpa using hr
      refine ⟨by omega, ?_⟩
      rw [List.getElem?_append_left (by rw [hlen]; omega),
        show 2 ^ (m + 1) - 1 - E n = 2 ^ m - 1 - E (n / 2) by omega,
        List.getElem?_map, hg]
      simp only [Option.map_some]
      congr 1; omega
    · rw [h0] at hr
      have hr' : E n = E (n / 2) := by simpa using hr
      refine ⟨by omega, ?_⟩
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show 2 ^ (m + 1) - 1 - E n - 2 ^ m = 2 ^ m - 1 - E (n / 2) by omega,
        List.getElem?_map, hg]
      simp only [Option.map_some]
      congr 1; omega

lemma S1 : ∀ m j : ℕ, j < 2 ^ m → ∃ n, 2 ^ m ≤ n ∧ n < 2 ^ (m + 1) ∧ E n = j := by
  intro m
  induction m with
  | zero =>
    intro j hj
    exact ⟨1, by simp, by simp, by rw [E_one]; simp at hj; omega⟩
  | succ m ih =>
    intro j hj
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hp2 : 2 ^ (m + 1 + 1) = 2 * (2 * 2 ^ m) := by ring
    by_cases h : j < 2 ^ m
    · obtain ⟨v, h1, h2, h3⟩ := ih j h
      refine ⟨2 * v + 1, by omega, by omega, ?_⟩
      rw [E_rec m v 1 h1 h2 (by norm_num), h3]; simp
    · obtain ⟨v, h1, h2, h3⟩ := ih (j - 2 ^ m) (by omega)
      refine ⟨2 * v + 0, by omega, by omega, ?_⟩
      rw [E_rec m v 0 h1 h2 (by norm_num), h3]; simp; omega

lemma J_pair (n : ℕ) : J (n + 1) + J n = 2 ^ n := by
  induction n with
  | zero => simp [J]
  | succ n ih => rw [J, pow_succ]; omega

lemma J_add_two (n : ℕ) : J (n + 2) = J n + 2 ^ n := by
  have := J_pair n
  rw [J]; omega

lemma J_grow (a N : ℕ) : J a + N ≤ J (a + 2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := J_add_two (a + 2 * N)
    have hpos : 0 < 2 ^ (a + 2 * N) := Nat.pow_pos (by norm_num)
    rw [show a + 2 * (N + 1) = a + 2 * N + 2 by ring]
    omega

lemma J_one : J 1 = 1 := rfl
lemma J_two : J 2 = 1 := rfl

lemma find (a c : ℕ) (h : J a ≤ c) : ∃ t, J (a + 2 * t) ≤ c ∧ c < J (a + 2 * t + 2) := by
  have key : ∀ N, c < J (a + 2 * N) → ∃ t, J (a + 2 * t) ≤ c ∧ c < J (a + 2 * t + 2) := by
    intro N
    induction N with
    | zero => intro hc; simp at hc; omega
    | succ N ih =>
      intro hc
      by_cases h' : c < J (a + 2 * N)
      · exact ih h'
      · exact ⟨N, by omega, by rw [show a + 2 * N + 2 = a + 2 * (N + 1) by ring]; exact hc⟩
  have := J_grow a (c + 1)
  exact key (c + 1) (by omega)

lemma right_len (t : ℕ) : (rightList t).length = J (2 * t + 1) := by
  induction t with
  | zero => simp [rightList, B, J]
  | succ t ih =>
    rw [rightList, List.length_append, ih, B_length,
      show 2 * (t + 1) + 1 = 2 * t + 1 + 2 by ring, J_add_two (2 * t + 1)]

lemma left_len (t : ℕ) : (leftList t).length = J (2 * t + 2) := by
  induction t with
  | zero => simp [leftList, B, J]
  | succ t ih =>
    rw [leftList, List.length_append, ih, List.length_reverse, B_length,
      show 2 * (t + 1) + 2 = 2 * t + 2 + 2 by ring, J_add_two (2 * t + 2)]

lemma stab (f g : ℕ → List ℕ) (hf : ∀ t, f (t + 1) = f t ++ g t)
    (hlen : ∀ t, t < (f t).length) {t k v : ℕ} (h : (f t)[k]? = some v) :
    (f k).getD k 0 = v := by
  have pre : ∀ a d, ∃ s, f (a + d) = f a ++ s := by
    intro a d
    induction d with
    | zero => exact ⟨[], by simp⟩
    | succ d ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨s ++ g (a + d), by rw [← add_assoc, hf, hs, List.append_assoc]⟩
  have hk : k < (f t).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  rw [List.getD_eq_getElem?_getD]
  rcases le_total t k with htk | htk
  · obtain ⟨s, hs⟩ := pre t (k - t)
    rw [show t + (k - t) = k by omega] at hs
    rw [hs, List.getElem?_append_left hk, h]; rfl
  · obtain ⟨s, hs⟩ := pre k (t - k)
    rw [show k + (t - k) = t by omega] at hs
    rw [hs, List.getElem?_append_left (hlen k)] at h
    rw [h]; rfl

lemma right_lt (t : ℕ) : t < (rightList t).length := by
  have := J_grow 1 t
  rw [right_len, show 2 * t + 1 = 1 + 2 * t by ring]
  rw [J_one] at this; omega

lemma left_lt (t : ℕ) : t < (leftList t).length := by
  have := J_grow 2 t
  rw [left_len, show 2 * t + 2 = 2 + 2 * t by ring]
  rw [J_two] at this; omega

lemma right_val (L t n : ℕ) (hL : L = 2 * t + 1) (hlo : 2 ^ L ≤ n) (hhi : n < 2 ^ (L + 1)) :
    A368357 (J L + (2 ^ L - 1 - E n)) = n := by
  subst hL
  obtain ⟨he, hg⟩ := S2 _ n hlo hhi
  apply stab rightList (fun t => B (2 * t + 1)) (fun t => rfl) right_lt (t := t + 1)
  show (rightList t ++ B (2 * t + 1))[_]? = some n
  rw [List.getElem?_append_right (by rw [right_len]; omega), right_len, Nat.add_sub_cancel_left,
    ← C_odd]
  exact hg

lemma left_val (L t n : ℕ) (hL : L = 2 * t + 2) (hlo : 2 ^ L ≤ n) (hhi : n < 2 ^ (L + 1)) :
    A368358 (J L + (2 ^ L - 1 - E n)) = n := by
  subst hL
  obtain ⟨he, hg⟩ := S2 _ n hlo hhi
  apply stab leftList (fun t => (B (2 * t + 2)).reverse) (fun t => rfl) left_lt (t := t + 1)
  show (leftList t ++ (B (2 * t + 2)).reverse)[_]? = some n
  rw [List.getElem?_append_right (by rw [left_len]; omega), left_len, Nat.add_sub_cancel_left,
    ← C_even]
  exact hg

def F (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (Nat.log 2 n + 1) * ((J (Nat.log 2 n + 2) : ℤ) - ((BCR n / 2 : ℕ) : ℤ) - 1)

lemma F_eq (n L : ℕ) (hlo : 2 ^ L ≤ n) (hhi : n < 2 ^ (L + 1)) :
    F n = (-1 : ℤ) ^ (L + 1) * (((J L + 2 ^ L : ℕ) : ℤ) - (E n : ℤ) - 1) := by
  have h : Nat.log 2 n = L := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  unfold F E
  rw [h, J_add_two]

lemma arith (a p e : ℕ) (h : e < p) :
    ((a + p : ℕ) : ℤ) - (e : ℤ) - 1 = ((a + (p - 1 - e) : ℕ) : ℤ) := by omega

lemma P_nat (c : ℕ) : P (c : ℤ) = A368357 c := by simp [P]

lemma P_neg (c : ℕ) (hc : 0 < c) : P (-(c : ℤ)) = A368358 c := by
  unfold P
  rw [if_neg (by omega)]
  simp

lemma fwd (n : ℕ) (hn : 0 < n) : P (F n) = n := by
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 n := ⟨_, rfl⟩
  have hlo : 2 ^ L ≤ n := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨he, -⟩ := S2 L n hlo hhi
  rw [F_eq n L hlo hhi]
  rcases Nat.even_or_odd' L with ⟨t, ht | ht⟩
  · rcases t with _ | s
    · subst ht
      have h1 : n = 1 := by simp at hlo hhi; omega
      subst h1
      have h0 : (-1 : ℤ) ^ (2 * 0 + 1) * (((J (2 * 0) + 2 ^ (2 * 0) : ℕ) : ℤ) - (E 1 : ℤ) - 1)
          = ((0 : ℕ) : ℤ) := by
        rw [E_one]; simp [J]
      rw [h0, P_nat]
      simp [A368357, rightList, B]
    · have hpos : 0 < J L + (2 ^ L - 1 - E n) := by
        have := J_grow 2 s
        rw [J_two, show 2 + 2 * s = L by omega] at this
        omega
      rw [Odd.neg_one_pow ⟨s + 1, by omega⟩, neg_one_mul, arith _ _ _ he, P_neg _ hpos]
      exact left_val L s n (by omega) hlo hhi
  · rw [Even.neg_one_pow ⟨t + 1, by omega⟩, one_mul, arith _ _ _ he, P_nat]
    exact right_val L t n ht hlo hhi

lemma surj_aux (L c : ℕ) (h1 : J L ≤ c) (h2 : c < J (L + 2)) :
    ∃ n, 0 < n ∧ F n = (-1 : ℤ) ^ (L + 1) * (c : ℤ) := by
  have hJ := J_add_two L
  obtain ⟨n, hlo, hhi, hE⟩ := S1 L (J L + 2 ^ L - 1 - c) (by omega)
  have hpos : 0 < 2 ^ L := Nat.pow_pos (by norm_num)
  refine ⟨n, by omega, ?_⟩
  rw [F_eq n L hlo hhi, hE]
  congr 1
  omega

lemma surj (k : ℤ) : ∃ n, 0 < n ∧ F n = k := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · obtain ⟨t, h1, h2⟩ := find 2 (-k).toNat (by rw [J_two]; omega)
    obtain ⟨n, hn, hF⟩ := surj_aux (2 + 2 * t) _ h1 h2
    refine ⟨n, hn, ?_⟩
    rw [hF, Odd.neg_one_pow ⟨t + 1, by omega⟩]
    omega
  · subst hk
    refine ⟨1, by norm_num, ?_⟩
    rw [F_eq 1 0 (by simp) (by simp), E_one]
    simp [J]
  · obtain ⟨t, h1, h2⟩ := find 1 k.toNat (by rw [J_one]; omega)
    obtain ⟨n, hn, hF⟩ := surj_aux (1 + 2 * t) _ h1 h2
    refine ⟨n, hn, ?_⟩
    rw [hF, Even.neg_one_pow ⟨t + 1, by omega⟩]
    omega

end OMA.P368671

theorem OMA.solution : type_of% @OMA.S_oeis_a368671.main := by
  intro n hn k
  constructor
  · intro h
    obtain ⟨n', hn', hk⟩ := OMA.P368671.surj k
    have h2 := OMA.P368671.fwd n' hn'
    rw [hk, h] at h2
    have h3 : n = n' := by exact_mod_cast h2
    rw [h3]
    exact hk.symm
  · intro h
    rw [h]
    exact OMA.P368671.fwd n hn
