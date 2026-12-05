import OMAStatements.S_arxiv_2504_01364
import Mathlib

/-!
Disproof of Conjecture 10 of Berikkyzy, Hogenson, Kirsch, McDonald (arXiv:2504.01364).

Take ℓ = 2 (the properties 2-edge Hamiltonicity and 2-Hamiltonicity), n = 2m even with m ≥ 5,
and t = m + 1, so that t < (n+ℓ+1)/2 = m + 3/2. Then i₀ = m - 2 and

  s_t(G²_n(i₀)) = m·C(2m-1, m+1) + (m-2)·C(m, m+1) + 2·C(m+1, m+1) = m·X + 2,
  s_t(G²_n(1))  = 3·C(2m-1, m+1) + 1·C(3, m+1) + (2m-4)·C(2m-2, m+1) = 3X + (2m-4)·Y,

with X = C(2m-1, m+1), Y = C(2m-2, m+1) and (2m-1)·Y = (m-2)·X. Hence
(2m-1)·(s_t(G(i₀)) - s_t(G(1))) = (m-5)·X + 2(2m-1) > 0, so s_t(G(i₀)) > s_t(G(1)) for every
even n ≥ 10: there is no threshold N. (Here m = p + 5.) For example n = 10, t = 6 gives
422 > 420. Search: work/desk/pairs/scratch/arxiv-2504.01364/check10.py.
-/

namespace OMA.Arxiv250401364Disproof

open OMA.S_arxiv_2504_01364

theorem deg_A (a i c : ℕ) (x : Fin a) :
    (Finset.univ.filter ((Gr a i c).Adj (Sum.inl x))).card = a + i + c - 1 := by
  have : Finset.univ.filter ((Gr a i c).Adj (Sum.inl x)) = Finset.univ.erase (Sum.inl x) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    show (Sum.inl x ≠ u ∧ _) ↔ _
    simp [part, eq_comm]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [Fintype.card_sum]
  omega

theorem deg_B (a i c : ℕ) (y : Fin i) :
    (Finset.univ.filter ((Gr a i c).Adj (Sum.inr (Sum.inl y)))).card = a := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∀ x : Fin a, (Gr a i c).Adj (Sum.inr (Sum.inl y)) (Sum.inl x) :=
    fun x => ⟨by simp, by simp [part]⟩
  have h2 : ∀ w : Fin i, ¬ (Gr a i c).Adj (Sum.inr (Sum.inl y)) (Sum.inr (Sum.inl w)) :=
    fun w h => by rcases h.2 with h | h | h <;> simp [part] at h
  have h3 : ∀ w : Fin c, ¬ (Gr a i c).Adj (Sum.inr (Sum.inl y)) (Sum.inr (Sum.inr w)) :=
    fun w h => by rcases h.2 with h | h | h <;> simp [part] at h
  simp [h1, h2, h3]

theorem deg_C (a i c : ℕ) (z : Fin c) :
    (Finset.univ.filter ((Gr a i c).Adj (Sum.inr (Sum.inr z)))).card = a + c - 1 := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∀ x : Fin a, (Gr a i c).Adj (Sum.inr (Sum.inr z)) (Sum.inl x) :=
    fun x => ⟨by simp, by simp [part]⟩
  have h2 : ∀ w : Fin i, ¬ (Gr a i c).Adj (Sum.inr (Sum.inr z)) (Sum.inr (Sum.inl w)) :=
    fun w h => by rcases h.2 with h | h | h <;> simp [part] at h
  have h3 : ∀ w : Fin c, (Gr a i c).Adj (Sum.inr (Sum.inr z)) (Sum.inr (Sum.inr w)) ↔ z ≠ w :=
    fun w => ⟨fun h hzw => h.1 (by rw [hzw]), fun h => ⟨by simpa using h, by simp [part]⟩⟩
  simp only [h1, h2, h3, if_true, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_const_zero, zero_add]
  rw [← Finset.card_filter, Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  have : 0 < c := Fin.pos z
  omega

theorem st_formula {a i c : ℕ} (a' i' c' n1 n2 t : ℕ) (ha : a = a') (hi : i = i') (hc : c = c')
    (h1 : a' + i' + c' - 1 = n1) (h2 : a' + c' - 1 = n2) (ht : t ≠ 1) :
    st t (Gr a i c) = a' * n1.choose t + i' * a'.choose t + c' * n2.choose t := by
  subst ha hi hc h1 h2
  unfold st
  rw [if_neg ht, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [deg_A, deg_B, deg_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

end OMA.Arxiv250401364Disproof

open OMA.S_arxiv_2504_01364 OMA.Arxiv250401364Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_01364.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 2 (by norm_num)
  have H := hN (2 * N + 10) (by omega) (by push_cast; omega) (N + 6) (by omega) (by omega)
    (by push_cast; omega)
  have hi0 : i0 (2 * N + 10) 2 = N + 3 := by unfold i0; push_cast; omega
  rw [st_formula (N + 5) (N + 3) 2 (2 * N + 9) (N + 6) (N + 6) (by rw [hi0]; omega) hi0
      (by rw [hi0]; push_cast; omega) (by omega) (by omega) (by omega),
    st_formula 3 1 (2 * N + 6) (2 * N + 9) (2 * N + 8) (N + 6) (by omega) rfl
      (by push_cast; omega) (by omega) (by omega) (by omega)] at H
  rw [Nat.choose_eq_zero_of_lt (by omega : N + 5 < N + 6), Nat.choose_self,
    Nat.choose_eq_zero_of_lt (by omega : 3 < N + 6)] at H
  have hid : (2 * N + 8).choose (N + 6) * (2 * N + 9) = (2 * N + 9).choose (N + 6) * (N + 3) := by
    have := Nat.choose_mul_succ_eq (2 * N + 8) (N + 6)
    rw [show 2 * N + 8 + 1 = 2 * N + 9 by ring, show 2 * N + 9 - (N + 6) = N + 3 by omega] at this
    exact this
  set X := (2 * N + 9).choose (N + 6)
  set Y := (2 * N + 8).choose (N + 6)
  have h3 := Nat.mul_lt_mul_of_pos_left H (by omega : 0 < 2 * N + 9)
  nlinarith [hid, h3, Nat.zero_le (N * X)]
