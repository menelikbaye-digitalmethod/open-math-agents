import OMAStatements.S_mo_372513
import Mathlib
open OMA.S_mo_372513
open Finset
private noncomputable def energy {n : ℕ} (op : Fin n → Fin n → Fin n) (L : List (Rect n)) := ∑ x, ∑ y, ∑ z, (err op L x y z)^2
private lemma step {n : ℕ} (op : Fin n → Fin n → Fin n) (L : List (Rect n)) (X Y : Finset (Fin n)) (z : Fin n) (a : ℝ) : energy op ((X,Y,z,a)::L) = energy op L - 2*a*(∑ x ∈ X, ∑ y ∈ Y, err op L x y z) + X.card*Y.card*a^2 := by
  classical
  have hh (x y w : Fin n) : (err op ((X,Y,z,a)::L) x y w)^2 = (err op L x y w)^2 - (if x ∈ X then if y ∈ Y then if w=z then 2*a*err op L x y w else 0 else 0 else 0) + (if x ∈ X then if y ∈ Y then if w=z then a^2 else 0 else 0 else 0) := by
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ Y <;> by_cases hw : w=z <;> simp [err,valR,hx,hy,hw] <;> ring
  unfold energy
  simp_rw [hh]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter]
  simp [← Finset.mul_sum] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_372513.main := by
  classical
  intro e he
  obtain ⟨K,hK⟩ := exists_nat_gt (1/e^2)
  refine ⟨K, ?_⟩
  intro n hn op
  let D := e^2*(n:ℝ)^2
  have hd : 0 < D := by dsimp [D]; positivity
  have aux (k : ℕ) (L : List (Rect n)) (hlen : L.length+k ≤ K) (hE : energy op L < k*D) : ∃ M : List (Rect n), M.length ≤ K ∧ ∀ X Y : Finset (Fin n), ∀ z, |∑ x ∈ X, ∑ y ∈ Y, err op M x y z| ≤ e*(n:ℝ)^2 := by
    induction k generalizing L with
    | zero => have h : 0 ≤ energy op L := by unfold energy; positivity
              simp at hE; linarith
    | succ k ih =>
      by_cases hg : ∀ X Y : Finset (Fin n), ∀ z, |∑ x ∈ X, ∑ y ∈ Y, err op L x y z| ≤ e*(n:ℝ)^2
      · exact ⟨L,by omega,hg⟩
      push_neg at hg
      obtain ⟨X,Y,z,hz⟩ := hg
      let s := ∑ x ∈ X, ∑ y ∈ Y, err op L x y z
      let a := if 0 ≤ s then e else -e
      have ha : a*s = e*|s| := by dsimp only [a]; split_ifs with h <;> simp [abs_of_nonneg, *] <;> rw [abs_of_neg (lt_of_not_ge h)] <;> ring
      have haa : a^2=e^2 := by dsimp only [a]; split_ifs <;> ring
      have hc : (X.card:ℝ)*Y.card ≤ (n:ℝ)^2 := by rw [sq]; gcongr <;> exact_mod_cast (Fintype.card_fin n ▸ Finset.card_le_univ _)
      apply ih ((X,Y,z,a)::L) (by simp; omega)
      rw [step,haa,show 2*a*(∑ x ∈ X, ∑ y ∈ Y, err op L x y z) = 2*(a*s) by dsimp [s]; ring, ha]
      change e*(n:ℝ)^2 < |s| at hz
      simp only [Nat.cast_succ] at hE
      dsimp only [D] at *
      nlinarith [mul_lt_mul_of_pos_left hz he, mul_le_mul_of_nonneg_right hc (sq_nonneg e)]
  apply aux K [] (by simp)
  have h1 : 1 < (K:ℝ)*e^2 := (div_lt_iff₀ (sq_pos_of_pos he)).mp hK
  have h0 : energy op [] = (n:ℝ)^2 := by simp [energy,err,eq_comm,sq]
  rw [h0]; dsimp [D]; nlinarith [mul_lt_mul_of_pos_right h1 (show 0 < (n:ℝ)^2 by positivity)]
