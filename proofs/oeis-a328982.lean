import OMAStatements.S_oeis_a328982

-- Problem: oeis-a328982 (statement written in this run, statements/oeis-a328982.lean)
-- Credit: @julianibarz

namespace A328982
open OMA.S_oeis_a328982

def eps (m : ℕ) : ℕ := m.factorization 2 % 2

theorem eps_bound (m : ℕ) : eps m < 2 := Nat.mod_lt _ (by omega)

theorem eps_zero : eps 0 = 0 := by simp [eps]

theorem eps_odd (m : ℕ) : eps (2*m+1) = 0 := by
  have h : ¬ 2 ∣ 2*m+1 := by omega
  simp [eps, Nat.factorization_eq_zero_of_not_dvd h]

theorem eps_double (m : ℕ) (hm : 0 < m) : eps (2*m) + eps m = 1 := by
  have h : (2*m).factorization 2 = 1 + m.factorization 2 := by
    rw [Nat.factorization_mul (by omega) (by omega : m ≠ 0)]
    simp [Nat.prime_two.factorization]
  unfold eps
  rw [h]
  omega

def seq (i : ℕ) : ℕ :=
  let m := i / 4
  if i % 4 = 0 then 10*m+1+eps m
  else if i % 4 = 1 then 5*m+3
  else if i % 4 = 2 then 10*m+7
  else 5*(m+1)

theorem seq0 (m : ℕ) : seq (4*m) = 10*m+1+eps m := by
  simp [seq, show 4*m/4 = m by omega]

theorem seq1 (m : ℕ) : seq (4*m+1) = 5*m+3 := by
  simp [seq, show (4*m+1)/4 = m by omega, show (4*m+1)%4 = 1 by omega]

theorem seq2 (m : ℕ) : seq (4*m+2) = 10*m+7 := by
  simp [seq, show (4*m+2)/4 = m by omega, show (4*m+2)%4 = 2 by omega]

theorem seq3 (m : ℕ) : seq (4*m+3) = 5*(m+1) := by
  simp [seq, show (4*m+3)/4 = m by omega, show (4*m+3)%4 = 3 by omega]

theorem seq_zero : seq 0 = 1 := by simpa [eps_zero] using seq0 0

theorem diff_zero : difference seq 0 = 2 := by
  have h : seq 1 = 3 := seq1 0
  change (seq 1 : ℤ) - (seq 0 : ℤ) = 2
  rw [h, seq_zero]
  decide

theorem diff0 (m : ℕ) :
    difference seq (4*(m+1)) = -((5 : ℤ)*(m+1)-2+eps (m+1)) := by
  simp only [difference, seq0, seq1]
  omega

theorem diff1 (m : ℕ) : difference seq (4*m+1) = (5 : ℤ)*m+4 := by
  have h : 4*m+1+1 = 4*m+2 := by omega
  simp only [difference, h, seq1, seq2]
  omega

theorem diff2 (m : ℕ) : difference seq (4*m+2) = -((5 : ℤ)*m+2) := by
  have h : 4*m+2+1 = 4*m+3 := by omega
  simp only [difference, h, seq2, seq3]
  omega

theorem diff3 (m : ℕ) :
    difference seq (4*m+3) = (5 : ℤ)*(m+1)+1+eps (m+1) := by
  have h : 4*m+3+1 = 4*(m+1) := by omega
  simp only [difference, h, seq3, seq0]
  omega

theorem index_cases (i : ℕ) :
    (∃ m, i = 4*m) ∨ (∃ m, i = 4*m+1) ∨
    (∃ m, i = 4*m+2) ∨ (∃ m, i = 4*m+3) := by
  have h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl ⟨i/4, by omega⟩
  · exact Or.inr (Or.inl ⟨i/4, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i/4, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i/4, by omega⟩))

theorem diff_index_cases (i : ℕ) :
    i = 0 ∨ (∃ m, i = 4*(m+1)) ∨ (∃ m, i = 4*m+1) ∨
    (∃ m, i = 4*m+2) ∨ (∃ m, i = 4*m+3) := by
  rcases index_cases i with ⟨m, rfl⟩ | h | h | h
  · cases m with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr (Or.inl ⟨m, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem seq_pos (i : ℕ) : 0 < seq i := by
  rcases index_cases i with ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ <;>
    simp only [seq0, seq1, seq2, seq3] <;> omega

theorem seq_injective : Function.Injective seq := by
  intro i j h
  rcases index_cases i with ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ <;>
    rcases index_cases j with ⟨n,rfl⟩ | ⟨n,rfl⟩ | ⟨n,rfl⟩ | ⟨n,rfl⟩ <;>
    simp only [seq0, seq1, seq2, seq3] at h <;>
    have hm := eps_bound m <;> have hn := eps_bound n <;> omega

theorem diff_injective : Function.Injective (difference seq) := by
  intro i j h
  rcases diff_index_cases i with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ <;>
    rcases diff_index_cases j with rfl | ⟨n,rfl⟩ | ⟨n,rfl⟩ | ⟨n,rfl⟩ | ⟨n,rfl⟩ <;>
    simp only [diff_zero, diff0, diff1, diff2, diff3] at h <;>
    try have hm := eps_bound (m+1)
  all_goals try have hn := eps_bound (n+1)
  all_goals omega

theorem high0_ne_up3 (m q : ℕ) (hq : 0 < q) :
    10*m+1+eps m ≠ 5*q+1+eps q := by
  intro h
  have hm := eps_bound m
  have hq' := eps_bound q
  have he : q = 2*m := by omega
  subst q
  have hf := eps_double m (by omega)
  omega

theorem high2_ne_up3 (m q : ℕ) : 10*m+7 ≠ 5*q+1+eps q := by
  intro h
  have hq := eps_bound q
  have he : q = 2*m+1 := by omega
  subst q
  have hf := eps_odd m
  omega

theorem seq_diff_disjoint (i j : ℕ) : (seq i : ℤ) ≠ difference seq j := by
  rcases index_cases i with ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ <;>
    rcases diff_index_cases j with rfl | ⟨n,rfl⟩ | ⟨n,rfl⟩ | ⟨n,rfl⟩ | ⟨n,rfl⟩ <;>
    simp only [seq0, seq1, seq2, seq3, diff_zero, diff0, diff1, diff2, diff3] <;>
    have hm := eps_bound m
  all_goals try have hn := eps_bound (n+1)
  all_goals try omega
  · intro he
    have hm0 : m = 0 := by omega
    subst m
    rw [eps_zero] at he
    omega
  · have h := high0_ne_up3 m (n+1) (by omega)
    omega
  · have h := high2_ne_up3 m (n+1)
    omega

theorem seq_admissible : admissible seq :=
  ⟨seq_pos, seq_injective, diff_injective, seq_diff_disjoint⟩

theorem negative_terms (k : ℕ) : occursInA328982 k ↔ ∃ i, difference seq i = -(k : ℤ) := by
  constructor
  · rintro (⟨m,rfl⟩ | ⟨m,hm,rfl⟩)
    · exact ⟨4*m+2, by rw [diff2]; omega⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
      exact ⟨4*(n+1), by rw [diff0]; change _ = -(↑(5*(n+1)-2+eps (n+1)) : ℤ); omega⟩
  · rintro ⟨i,hi⟩
    rcases diff_index_cases i with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ <;>
      simp only [diff_zero, diff0, diff1, diff2, diff3] at hi
    · omega
    · exact Or.inr ⟨m+1, by omega, by change k = 5*(m+1)-2+eps (m+1); omega⟩
    · omega
    · exact Or.inl ⟨m, by omega⟩
    · omega

end A328982

namespace A328982
open OMA.S_oeis_a328982

-- A value is occupied after reading through the term of index i.
def occupied (i x : ℕ) : Prop :=
  (∃ j, j ≤ i ∧ seq j = x) ∨ (∃ j, j < i ∧ difference seq j = (x : ℤ))

theorem occupied_mono {i j x : ℕ} (h : i ≤ j) (hx : occupied i x) :
    occupied j x := by
  rcases hx with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
  · exact Or.inl ⟨k, by omega, he⟩
  · exact Or.inr ⟨k, by omega, he⟩

theorem early_high (q : ℕ) (hq : 0 < q) :
    occupied (4*q-1) (5*q+2-eps q) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, q = 2*m ∨ q = 2*m+1 :=
    ⟨q/2, by omega⟩
  · have he := eps_double m (by omega)
    exact Or.inl ⟨4*m, by omega, by rw [seq0]; omega⟩
  · have he := eps_odd m
    exact Or.inl ⟨4*m+2, by omega, by rw [seq2, he]; omega⟩

theorem low_used (q : ℕ) (hq : 0 < q) : occupied (4*q-1) (5*q) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m+1 := ⟨q-1, by omega⟩
  exact Or.inl ⟨4*m+3, by omega, seq3 m⟩

theorem used_before_lowB (q x : ℕ) (hq : 0 < q)
    (hlo : 5*q ≤ x) (hhi : x < 5*q+3) : occupied (4*q) x := by
  have he := eps_bound q
  by_cases h0 : x = 5*q
  · rw [h0]
    exact occupied_mono (by omega) (low_used q hq)
  by_cases h1 : x = 5*q+2-eps q
  · rw [h1]
    exact occupied_mono (by omega) (early_high q hq)
  have h2 : x = 5*q+1+eps q := by omega
  obtain ⟨m, rfl⟩ : ∃ m, q = m+1 := ⟨q-1, by omega⟩
  exact Or.inr ⟨4*m+3, by omega, by rw [diff3]; omega⟩

theorem used_at_lowB_in_block (q x : ℕ) (hpos : 0 < x)
    (hlo : 5*q ≤ x) (hhi : x ≤ 5*q+3) : occupied (4*q+1) x := by
  by_cases h3 : x = 5*q+3
  · exact Or.inl ⟨4*q+1, le_rfl, (seq1 q).trans h3.symm⟩
  by_cases hq : q = 0
  · subst q
    have hx : x = 1 ∨ x = 2 := by omega
    rcases hx with rfl | rfl
    · exact Or.inl ⟨0, by omega, seq_zero⟩
    · exact Or.inr ⟨0, by omega, diff_zero⟩
  exact occupied_mono (by omega) (used_before_lowB q x (by omega) hlo (by omega))

theorem used_in_block (q x : ℕ) (hpos : 0 < x)
    (hlo : 5*q ≤ x) (hhi : x < 5*(q+1)) : occupied (4*q+2) x := by
  by_cases h4 : x = 5*q+4
  · exact Or.inr ⟨4*q+1, by omega, by rw [diff1]; omega⟩
  exact occupied_mono (by omega) (used_at_lowB_in_block q x hpos hlo (by omega))

theorem used_earlier (q x : ℕ) (hpos : 0 < x) (hhi : x < 5*q) :
    occupied (4*q-2) x := by
  have hx := used_in_block (x/5) x hpos (by omega) (by omega)
  exact occupied_mono (by omega) hx

theorem used_at_lowB (q x : ℕ) (hpos : 0 < x) (hhi : x ≤ 5*q+3) :
    occupied (4*q+1) x := by
  by_cases hlo : 5*q ≤ x
  · exact used_at_lowB_in_block q x hpos hlo hhi
  · exact occupied_mono (by omega) (used_earlier q x hpos (by omega))

theorem used_at_lowA (q x : ℕ) (hq : 0 < q) (hpos : 0 < x) (hhi : x ≤ 5*q) :
    occupied (4*q-1) x := by
  by_cases he : x = 5*q
  · simpa only [he] using low_used q hq
  exact occupied_mono (by omega) (used_earlier q x hpos (by omega))

theorem smaller_blocked (i x : ℕ) (hx : 0 < x) (hlt : x < seq (i+1)) :
    occupied i x ∨ (seq i ≤ x ∧ occupied i (x-seq i)) := by
  rcases diff_index_cases i with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩ | ⟨m,rfl⟩
  · change x < seq 1 at hlt
    rw [show seq 1 = 3 from seq1 0] at hlt
    have he : x = 1 ∨ x = 2 := by omega
    rcases he with rfl | rfl
    · exact Or.inl (Or.inl ⟨0, le_rfl, seq_zero⟩)
    · right
      rw [seq_zero]
      exact ⟨by omega, Or.inl ⟨0, le_rfl, seq_zero⟩⟩
  · left
    rw [seq1] at hlt
    by_cases hlo : x < 5*(m+1)
    · exact occupied_mono (by omega) (used_earlier (m+1) x hx hlo)
    · exact used_before_lowB (m+1) x (by omega) (by omega) hlt
  · have h : seq (4*m+1+1) = 10*m+7 := by
      rw [show 4*m+1+1 = 4*m+2 by omega, seq2]
    rw [seq1]
    by_cases hlo : x ≤ 5*m+3
    · exact Or.inl (used_at_lowB m x hx hlo)
    · exact Or.inr ⟨by omega, used_at_lowB m _ (by omega) (by omega)⟩
  · left
    have h : seq (4*m+2+1) = 5*(m+1) := by
      rw [show 4*m+2+1 = 4*m+3 by omega, seq3]
    exact occupied_mono (by omega)
      (used_earlier (m+1) x hx (by omega))
  · have h : seq (4*m+3+1) = 10*(m+1)+1+eps (m+1) := by
      rw [show 4*m+3+1 = 4*(m+1) by omega, seq0]
    have he : 4*m+3 = 4*(m+1)-1 := by omega
    rw [seq3]
    by_cases hlo : x ≤ 5*(m+1)
    · exact Or.inl (occupied_mono (by omega) (used_at_lowA (m+1) x (by omega) hx hlo))
    right
    refine ⟨by omega, ?_⟩
    by_cases hd : x-5*(m+1) ≤ 5*(m+1)
    · exact occupied_mono (by omega) (used_at_lowA (m+1) _ (by omega) (by omega) hd)
    have hb := eps_bound (m+1)
    have hf : x-5*(m+1) = 5*(m+1)+2-eps (m+1) := by omega
    rw [hf, he]
    exact early_high (m+1) (by omega)

theorem blocked_for_admissible {t : ℕ → ℕ} (ht : admissible t) (i : ℕ)
    (hprev : ∀ j, j ≤ i → t j = seq j) :
    ¬ t (i+1) < seq (i+1) := by
  intro hlt
  obtain ⟨hpos, hinj, hdiff, hdisj⟩ := ht
  have hprevDiff (j : ℕ) (hj : j < i) : difference t j = difference seq j := by
    simp only [difference, hprev j (by omega), hprev (j+1) (by omega)]
  rcases smaller_blocked i (t (i+1)) (hpos _) hlt with h | ⟨hle,h⟩
  · rcases h with ⟨j,hj,hval⟩ | ⟨j,hj,hval⟩
    · have he : t j = t (i+1) := (hprev j hj).trans hval
      have hidx := hinj he
      omega
    · exact hdisj (i+1) j ((hprevDiff j hj).trans hval).symm
  · have hd : difference t i = ((t (i+1)-seq i : ℕ) : ℤ) := by
      unfold difference
      rw [hprev i le_rfl]
      omega
    rcases h with ⟨j,hj,hval⟩ | ⟨j,hj,hval⟩
    · have he : t j = t (i+1)-seq i := (hprev j hj).trans hval
      apply hdisj j i
      rw [he, hd]
    · have he := hdiff ((hprevDiff j hj).trans (hval.trans hd.symm))
      omega

theorem seq_le_of_prefix {t : ℕ → ℕ} (ht : admissible t) (i : ℕ)
    (hprev : ∀ j, j < i → t j = seq j) : seq i ≤ t i := by
  cases i with
  | zero =>
    rw [seq_zero]
    exact ht.1 0
  | succ i =>
    exact le_of_not_gt (blocked_for_admissible ht i (fun j hj => hprev j (by omega)))

theorem seq_least (t : ℕ → ℕ) (ht : admissible t) :
    t = seq ∨ Pi.Lex (· < ·) (· < ·) seq t := by
  classical
  by_cases h : t = seq
  · exact Or.inl h
  have hex : ∃ i, t i ≠ seq i := by
    by_contra hn
    apply h
    funext i
    by_contra hi
    exact hn ⟨i, hi⟩
  let i := Nat.find hex
  have hne : t i ≠ seq i := Nat.find_spec hex
  have hprev (j : ℕ) (hj : j < i) : t j = seq j := by
    by_contra hn
    have hmin := Nat.find_min' hex hn
    change i ≤ j at hmin
    omega
  right
  exact ⟨i, fun j hj => (hprev j hj).symm, lt_of_le_of_ne (seq_le_of_prefix ht i hprev) hne.symm⟩

end A328982

theorem OMA.solution : type_of% @OMA.S_oeis_a328982.main := by
  exact ⟨A328982.seq, A328982.seq_admissible, A328982.seq_least, A328982.negative_terms⟩
