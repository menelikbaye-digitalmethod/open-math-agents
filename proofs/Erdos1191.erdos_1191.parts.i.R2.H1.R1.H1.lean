import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1
import Mathlib

namespace Erd1191ZeroDensity

open Finset

noncomputable def mass (A : Set ℕ) (u v : ℕ) := (A ∩ Set.Ioc u v).ncard

lemma split_mass (A : Set ℕ) {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    mass A u v + mass A v w = mass A u w := by
  have split : (A ∩ Set.Ioc u v) ∪ (A ∩ Set.Ioc v w) = A ∩ Set.Ioc u w := by
    ext x
    by_cases hx : x ∈ A
    · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioc, hx, true_and]
      omega
    · simp [hx]
  have sep : Disjoint (A ∩ Set.Ioc u v) (A ∩ Set.Ioc v w) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2.2) hy.2.1
  unfold mass
  rw [← split, Set.ncard_union_eq sep ((Set.finite_Ioc u v).subset Set.inter_subset_right)
    ((Set.finite_Ioc v w).subset Set.inter_subset_right)]

lemma sum_bins (A : Set ℕ) (X u v : ℕ) (huv : u ≤ v) :
    ∑ i ∈ Ico u v, mass A (i * X) ((i+1)*X) = mass A (u*X) (v*X) := by
  induction v, huv using Nat.le_induction with
  | base => simp [mass]
  | succ v hv ih =>
    rw [sum_Ico_succ_top hv, ih]
    exact split_mass A (Nat.mul_le_mul_right X hv) (Nat.mul_le_mul_right X (Nat.le_succ _))

lemma energy (A : Set ℕ) (d C J s : ℕ) (hd : 0 < d) (hs : 0 < s)
    (upper : ∀ j, J ≤ j → (A ∩ Set.Icc 1 (2^j)).ncard ^ 2 * j ≤ C * 2^j)
    (ann : ∀ j, max J (max s 1) ≤ j →
      2^(j+s) < 4*d*(mass A (2^j) (2^(j+s)))^2*(j+s))
    (D : ℕ → ℕ)
    (pairs : ∀ m T : ℕ, ∑ t ∈ range T, mass A (t*2^m) ((t+1)*2^m) *
      (mass A (t*2^m) ((t+1)*2^m) - 1) ≤ 2 * D m)
    (sparse : ∀ M : ℕ, 1 ≤ M → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M * D m ≤ 2^m) :
    False := by
  classical
  let P := 8*d*s
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨m₀, hD⟩ := sparse (4*P) (by omega)
  let N := 1 + J + s + m₀ + C * (2*P)^2
  let m := s * N
  have hNm : N ≤ m := by dsimp [m]; nlinarith
  have hN : 0 < N := by dsimp [N]; omega
  have hm₀ : m₀ ≤ m := by dsimp [N] at hNm; omega
  have hmJ : J ≤ m := by dsimp [N] at hNm; omega
  have hms : s ≤ m := by dsimp [N] at hNm; omega
  have hmBig : C*(2*P)^2 ≤ 2*m := by dsimp [N] at hNm; omega
  let X := 2^m
  have hX : 0 < X := by dsimp [X]; positivity
  let b := fun t : ℕ => mass A (t*X) ((t+1)*X)
  let E := fun v : ℕ => ∑ t ∈ range v, (b t)^2
  let T := fun i : ℕ => 2^(s*i)
  have step (i : ℕ) (hi : i < N) : X + 8*d*m * E (T i) < 8*d*m * E (T (i+1)) := by
    let j := m+s*i
    have hj : max J (max s 1) ≤ j := by simp only [sup_le_iff]; dsimp [j]; omega
    have his : s*(i+1) ≤ m := Nat.mul_le_mul_left s hi
    have hj2 : j+s ≤ 2*m := by dsimp [j]; rw [Nat.mul_add_one] at his; omega
    have ht : T i ≤ T (i+1) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left s (Nat.le_succ i))
    have ha : T i*X = 2^j := by dsimp [T,X,j]; rw [← pow_add]; congr 1; omega
    have hb : T (i+1)*X = 2^(j+s) := by dsimp [T,X,j]; rw [← pow_add,Nat.mul_add_one]; congr 1; omega
    let I := Ico (T i) (T (i+1))
    let Q := ∑ t ∈ I, (b t)^2
    have hcard : I.card ≤ T (i+1) := by dsimp [I]; rw [Nat.card_Ico]; omega
    have cauchy := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℕ)) b
    have cs : (mass A (2^j) (2^(j+s)))^2 ≤ T (i+1)*Q := by
      change _ ≤ _ * ∑ t ∈ I, (b t)^2
      calc
        _ = (∑ t ∈ I, b t)^2 := by rw [← ha, ← hb, ← sum_bins A X _ _ ht]
        _ ≤ I.card * ∑ t ∈ I, (b t)^2 := by simpa using cauchy
        _ ≤ _ := Nat.mul_le_mul_right _ hcard
    have hmain : T (i+1)*X < T (i+1)*(8*d*m*Q) := calc
      _ = 2^(j+s) := hb
      _ < _ := ann j hj
      _ ≤ 4*d*(T (i+1)*Q)*(2*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ cs) hj2
      _ = _ := by ring
    have inc := Nat.lt_of_mul_lt_mul_left hmain
    have add : E (T i) + Q = E (T (i+1)) := sum_range_add_sum_Ico _ ht
    rw [← add, Nat.mul_add]
    omega
  have accum (i : ℕ) (hi : i ≤ N) : i*X ≤ 8*d*m*E (T i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have st := step i (by omega)
      have prev := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have last := step (N-1) (by omega)
  have prev := accum (N-1) (by omega)
  rw [Nat.sub_add_cancel hN] at last
  have hlow : N*X < 8*d*m*E (T N) := by
    calc
      N*X = (N-1)*X + X := by rw [← Nat.succ_mul, show (N-1).succ = N by omega]
      _ < _ := by omega
  have hlow' : X < P*E (T N) := by
    apply Nat.lt_of_mul_lt_mul_left (a := N)
    simpa [P,m,mul_assoc,mul_left_comm,mul_comm] using hlow
  have tx : T N = X := rfl
  let B := (A ∩ Set.Icc 1 (2^(2*m))).ncard
  have xt : X*X = 2^(2*m) := by dsimp [X]; rw [← pow_add]; congr 1; omega
  have bm : mass A (0*X) (T N*X) = B := by
    rw [tx,xt,zero_mul]
    congr 1
  have hbs : ∑ t ∈ range (T N), b t = B := by
    simpa [b, Nat.Ico_zero_eq_range] using (sum_bins A X 0 (T N) (Nat.zero_le _)).trans bm
  have ebs : E (T N) ≤ 2*D m + B := by
    have pair := pairs m (T N)
    change (∑ t ∈ range (T N), b t * (b t - 1)) ≤ _ at pair
    calc
      E (T N) = ∑ t ∈ range (T N), (b t * (b t - 1) + b t) := by
        apply sum_congr rfl
        intro t _
        cases h : b t <;> simp [pow_two,Nat.succ_mul,Nat.mul_succ]
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := Nat.add_le_add pair hbs.le
  have bound := upper (2*m) (by omega)
  change B^2 * (2*m) ≤ C * 2^(2*m) at bound
  rw [← xt] at bound
  have small : 2*P*B ≤ X := by
    by_cases hc : C = 0
    · rw [hc, zero_mul] at bound
      have bm0 : B = 0 := by
        by_contra ne
        have hpos := Nat.mul_pos (Nat.pow_pos (Nat.pos_of_ne_zero ne) (n := 2)) (by omega : 0 < 2*m)
        omega
      simp [bm0]
    have tmp : C * (2*P*B)^2 ≤ C * X^2 := calc
      _ = B^2 * (C*(2*P)^2) := by ring
      _ ≤ B^2 * (2*m) := Nat.mul_le_mul_left _ hmBig
      _ ≤ _ := by simpa [pow_two] using bound
    have := Nat.le_of_mul_le_mul_left tmp (by omega : 0 < C)
    nlinarith
  have dsmall := hD m hm₀
  change 4 * P * D m ≤ X at dsmall
  have upperE := Nat.mul_le_mul_left P ebs
  rw [Nat.mul_add] at upperE
  nlinarith only [hlow',upperE,small,dsmall]

end Erd1191ZeroDensity

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1.H1 := by
  intro d C J hd
  intro s A _ _ _ upper ann pairs sparse
  exact (Erd1191ZeroDensity.energy A d C J s hd (Nat.succ_pos _)
    upper ann _ pairs sparse).elim
