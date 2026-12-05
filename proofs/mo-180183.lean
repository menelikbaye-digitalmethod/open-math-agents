import OMAStatements.S_mo_180183
import Mathlib
open OMA.S_mo_180183
private lemma ac (p c : ℝ) (n : ℕ) : avg p n (fun _ => c) = c := by
  induction n with
  | zero => simp [avg]; ring
  | succ n ih => simp [avg, ih]; ring
private lemma am {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) {n : ℕ} {f g : (Fin (n+1) → Bool) → ℝ} (h : ∀ r, f r ≤ g r) : avg p n f ≤ avg p n g := by
  induction n with
  | zero => unfold avg; gcongr <;> first | apply h | linarith
  | succ n ih => unfold avg; gcongr <;> first | linarith | apply ih; intro; apply h
private lemma rm {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) {m n : ℕ} {f g : (Fin (m+1) → Fin (n+1) → Bool) → ℝ} (h : ∀ A, f A ≤ g A) : rows p n m f ≤ rows p n m g := by
  induction m with
  | zero => apply am hp hq; intro; apply h
  | succ m ih => apply am hp hq; intro; apply ih; intro; apply h
private noncomputable def z {n : ℕ} (r : Fin (n+2) → Bool) := sign (r 0) * sign (r 1)
private lemma rowmom (p c v : ℝ) (n : ℕ) : avg p (n+1) (fun r => (c + (z r - (2*p-1)^2))^2 + v) = c^2 + (1-(2*p-1)^4) + v := by
  cases n <;> simp [avg,z,sign,ac, Fin.cons_one] <;> ring
private lemma moment (p : ℝ) (n m : ℕ) (c : ℝ) : rows p (n+1) m (fun A => (c + ∑ i, (z (A i) - (2*p-1)^2))^2) = c^2 + (m+1)*(1-(2*p-1)^4) := by
  induction m generalizing c with
  | zero => simpa [rows] using rowmom p c 0 n
  | succ m ih =>
    have e (r : Fin (n+2) → Bool) (A : Fin (m+1) → Fin (n+2) → Bool) : (∑ i, (z (Fin.cons (α := fun _ => Fin (n+2) → Bool) r A i) - (2*p-1)^2)) = (z r - (2*p-1)^2) + ∑ i, (z (A i)-(2*p-1)^2) := by rw [Fin.sum_univ_succ]; rfl
    simp only [rows, e, ← add_assoc, ih, rowmom, Nat.cast_succ]; ring
private lemma bound {n m : ℕ} (A : Fin m → Fin (n+2) → Bool) (d : ℝ) (h : RIP A d) : (∑ i, z (A i)) ≤ d*m := by
  classical
  let x : Fin (n+2) → ℝ := Fin.cons 1 (Fin.cons 1 (fun _ => 0))
  have hx : (Finset.univ.filter (fun j => x j ≠ 0)).card ≤ 2 := by
    apply le_trans (Finset.card_le_card (t := {0,1}) _)
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · intro j; refine Fin.cases (by simp) (fun k => ?_) j
      refine Fin.cases (by simp) (fun l => ?_) k
      simp [x]
  have hh := (h x hx).2
  have eqn (r : Fin (n+2) → Bool) : (sign (r 0) + sign (r 1))^2 = 2+2*z r := by
    unfold z; cases r 0 <;> cases r 1 <;> norm_num [sign]
  simp [x, Fin.sum_univ_succ, eqn, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  linarith
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_180183.main := by
  intro p d hp hq _ hd hd' n m
  let b := (2*p-1)^2
  let M : ℝ := m+1
  have hM : 0 < M := by dsimp [M]; positivity
  have H : 0 < M*(b-d) := mul_pos hM (sub_pos.mpr hd')
  have point (A : Fin (m+1) → Fin (n+2) → Bool) : (if RIP A d then 1 else 0) * (M*(b-d))^2 ≤ (0 + ∑ i, (z (A i)-b))^2 := by
    split_ifs with h
    · have hb : (∑ i, z (A i)) ≤ d*M := by simpa [M] using bound A d h
      simp [Finset.sum_sub_distrib]; change (M*(b-d))^2 ≤ ((∑ i, z (A i))-M*b)^2
      nlinarith [sq_nonneg ((∑ i, z (A i)) - d*M), mul_nonneg H.le (sub_nonneg.mpr hb)]
    · simp [sq_nonneg]
  have scale (k : ℝ) (N : ℕ) (f : (Fin (N+1) → Bool) → ℝ) : avg p N (fun r => f r*k) = avg p N f*k := by
    induction N with
    | zero => simp [avg]; ring
    | succ N ih => simp [avg, ih]; ring
  have rs (k : ℝ) (M : ℕ) (f : (Fin (M+1) → Fin (n+2) → Bool) → ℝ) : rows p (n+1) M (fun A => f A*k) = rows p (n+1) M f*k := by
    induction M with
    | zero => simp [rows,scale]
    | succ M ih => simp [rows, ih, scale]
  have hh := rm hp.le hq.le point
  rw [rs, moment] at hh
  apply (le_div_iff₀ (mul_pos hM (sq_pos_of_pos (sub_pos.mpr hd')))).2
  apply le_of_mul_le_mul_left (a := M) _ hM
  dsimp [M,b] at *
  nlinarith [mul_nonneg hM.le (sq_nonneg ((2*p-1)^2))]
