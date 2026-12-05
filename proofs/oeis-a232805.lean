import OMAStatements.S_oeis_a232805
import Mathlib

namespace OMA.S_oeis_a232805

lemma p_lt (f : ℕ → ℕ) (k : ℕ) : k < pos f k := by
  induction k with
  | zero => simp [pos]
  | succ k ih => simp only [pos]; omega

lemma p_mono (f : ℕ → ℕ) : StrictMono (pos f) :=
  strictMono_nat_of_lt_succ fun k => by simp only [pos]; omega

lemma p_congr {f g : ℕ → ℕ} (k : ℕ) (h : ∀ j, 1 ≤ j → j ≤ k → f j = g j) :
    pos f k = pos g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pos]
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (k+1) (by omega) le_rfl]

def cand (f : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ (∀ j, 1 ≤ j → j < n → f j ≠ m) ∧ (m.Prime ↔ ∃ k, n = pos f k)}

lemma cand_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j < n → f j = g j) :
    cand f n = cand g n := by
  have e : ∀ k, n = pos f k ↔ n = pos g k := fun k => by
    by_cases hk : k < n
    · rw [p_congr (f := f) (g := g) k (fun j h1 h2 => h j h1 (by omega))]
    · have := p_lt f k
      have := p_lt g k
      constructor <;> intro <;> omega
  ext m
  refine and_congr_right' (and_congr (forall_congr' fun j => ?_)
    (iff_congr Iff.rfl (exists_congr e)))
  exact forall_congr' fun h1 => forall_congr' fun h2 => by rw [h j h1 h2]

lemma cand_ne (f : ℕ → ℕ) (n : ℕ) : (cand f n).Nonempty := by
  obtain ⟨N, hNd⟩ : ∃ N, N = (Finset.range n).sup f + 1 := ⟨_, rfl⟩
  have hN : ∀ m, N ≤ m → 0 < m ∧ ∀ j, 1 ≤ j → j < n → f j ≠ m := fun m hm => by
    refine ⟨by omega, fun j _ hj => ?_⟩
    have := Finset.le_sup (f := f) (Finset.mem_range.2 hj)
    omega
  by_cases h : ∃ k, n = pos f k
  · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes N
    exact ⟨p, (hN p hp).1, (hN p hp).2, iff_of_true hpp h⟩
  · have h4 : N ≤ 2 * (2 * N) := by omega
    refine ⟨2 * (2 * N), (hN _ h4).1, (hN _ h4).2, iff_of_false ?_ h⟩
    exact Nat.not_prime_mul (by norm_num) (by omega)

noncomputable def gr (n : ℕ) : ℕ :=
  sInf (cand (fun j => if h : j < n then gr j else 0) n)
termination_by n
decreasing_by exact h

lemma gr_eq (n : ℕ) : gr n = sInf (cand gr n) := by
  rw [gr]
  exact congrArg sInf (cand_congr fun j _ hj => dif_pos hj)

lemma gr_mem (n : ℕ) : 0 < gr n ∧ (∀ j, 1 ≤ j → j < n → gr j ≠ gr n) ∧
    ((gr n).Prime ↔ ∃ k, n = pos gr k) := by
  have h : sInf (cand gr n) ∈ cand gr n := Nat.sInf_mem (cand_ne gr n)
  rw [← gr_eq] at h
  exact h

lemma gr_valid : Valid gr := by
  refine ⟨fun i _ => (gr_mem i).1, fun i hi j hj h => ?_, fun i _ => (gr_mem i).2.2⟩
  rcases lt_trichotomy i j with c | c | c
  · exact absurd h ((gr_mem j).2.1 i hi c)
  · exact c
  · exact absurd h.symm ((gr_mem i).2.1 j hj c)

lemma getR (h : ℕ → ℕ) {i n : ℕ} (hi : i < n) : ((List.range n).map h).getD i 0 = h i := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma terms_eq (k : ℕ) : terms k = (List.range k).map (fun i => gr (i+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have mem : Extendable ((List.range (k+1)).map (fun i => gr (i+1))) :=
      ⟨gr, gr_valid, fun i hi => by
        have hi' : i < k+1 := by simpa using hi
        rw [getR _ hi']⟩
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil] at mem ⊢
    simp only [terms, ih]
    congr 2
    refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨gr (k+1), mem⟩ fun m hm => ?_)
    obtain ⟨f, hf, hag⟩ := hm
    have hl : ((List.range k).map (fun i => gr (i+1))).length = k := by simp
    have h1 : ∀ j, 1 ≤ j → j < k+1 → f j = gr j := fun j hj hjk => by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
      have hik : i < k := by omega
      rw [hag i (by simp; omega), List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hik.trans_eq hl.symm), ← List.getD_eq_getElem?_getD,
        getR _ hik]
    have h2 := hag k (by simp)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hl), hl,
      Nat.sub_self] at h2
    have h2' : f (k+1) = m := h2
    have h3 : m ∈ cand f (k+1) := by
      rw [← h2']
      exact ⟨hf.1 _ (by omega), fun j hj hjk e => by
        have := hf.2.1 (show 1 ≤ j from hj) (show 1 ≤ k+1 by omega) e
        omega, hf.2.2 _ (by omega)⟩
    rw [cand_congr h1] at h3
    rw [gr_eq]
    exact Nat.sInf_le h3

lemma bij : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have hv := gr_valid
  have ha : ∀ n, 1 ≤ n → a n = gr n := fun n hn => by
    rw [a, terms_eq, getR _ (show n - 1 < n by omega), Nat.sub_add_cancel hn]
  refine ⟨fun n hn => ?_, fun i hi j hj h => ?_, fun m hm => ?_⟩
  · show 1 ≤ a n
    rw [ha n hn]
    exact hv.1 n hn
  · rw [ha i hi, ha j hj] at h
    exact hv.2.1 hi hj h
  · by_contra hc
    have hno : ∀ i, 1 ≤ i → gr i ≠ m := fun i hi e => hc ⟨i, hi, (ha i hi).trans e⟩
    have key : ∀ h : ℕ → ℕ, Function.Injective h → (∀ k, 1 ≤ h k) →
        (∀ k, m.Prime ↔ ∃ p, h k = pos gr p) → False := by
      intro h hi h1 h3
      have hle : ∀ k, gr (h k) ≤ m := fun k => by
        have : m ∈ cand gr (h k) := ⟨hm, fun j hj _ => hno j hj, h3 k⟩
        rw [gr_eq]
        exact Nat.sInf_le this
      have : Function.Injective
          (fun k => (⟨gr (h k), Nat.lt_succ_of_le (hle k)⟩ : Fin (m+1))) :=
        fun x y e => hi (hv.2.1 (h1 x) (h1 y) (congrArg Fin.val e))
      exact not_injective_infinite_finite _ this
    by_cases hp : m.Prime
    · exact key (pos gr) (p_mono gr).injective
        (fun k => by have := p_lt gr k; omega) (fun k => iff_of_true hp ⟨k, rfl⟩)
    · have hnot : ∀ k, ¬ ∃ p, pos gr k + 1 = pos gr p := by
        rintro k ⟨p, e⟩
        have h1 : k < p := (p_mono gr).lt_iff_lt.1 (by omega)
        have h2 : pos gr (k+1) ≤ pos gr p := (p_mono gr).monotone h1
        simp only [pos] at h2
        have := hv.1 (k+1) (by omega)
        omega
      exact key (fun k => pos gr k + 1)
        (fun x y e => (p_mono gr).injective (Nat.add_right_cancel e))
        (fun k => Nat.succ_le_succ (Nat.zero_le _)) (fun k => iff_of_false hp (hnot k))

end OMA.S_oeis_a232805

theorem OMA.solution : type_of% @OMA.S_oeis_a232805.main := by
  exact OMA.S_oeis_a232805.bij
