import OMAStatements.S_mo_511546
import Mathlib
open OMA.S_mo_511546 Filter Topology
private def s (n : ℕ) : Seq := fun j => if j ≤ n then 1 else 0
private theorem step (e : ℕ → Seq) (a : Seq) (n j : ℕ) : P e a (n+1) j = P e a n j + a n * e n j := rfl
private theorem form (x : Seq) (n j : ℕ) : P s (fun k => x k - x (k+1)) n j = if j < n then x j - x n else 0 := by
 induction n with
 | zero => simp [P]
 | succ n ih => rw [step, ih]; unfold s; split_ifs <;> first | omega | grind
private theorem coeff (a : Seq) (n j : ℕ) (h : j < n) : P s a n j - P s a n (j+1) = a j := by
 have z : ∀ m k, m ≤ k → P s a m k = 0 := by
   intro m; induction m with
   | zero => simp [P]
   | succ m ih => intro k hk; rw [step, ih k (by omega)]; simp [s, show ¬ k ≤ m by omega]
 induction n with
 | zero => omega
 | succ n ih =>
   rw [step, step]; by_cases hj : j < n
   · have := ih hj; simp [s, Nat.le_of_lt hj, Nat.succ_le_of_lt hj]; linarith
   · have he : j = n := by omega
     subst j
     simp [z n n le_rfl, z n (n+1) (by omega), s]
theorem OMA.solution : type_of% @OMA.S_mo_511546.main := by
 refine ⟨s, ?_, ?_, ?_⟩
 · intro n; apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop (n+1)] with j hj; simp [s, show ¬j ≤ n by omega]
 · intro x hx
   refine ⟨fun k => x k - x (k+1), ?_, ?_⟩
   · intro ε hε; obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hx ε hε
     refine ⟨N, fun n hn j => ?_⟩; rw [form]; split_ifs with h
     · simpa [Real.dist_eq, abs_neg] using hN n hn
     · simpa [Real.dist_eq, abs_neg] using hN j (by omega)
   · intro a ha; funext j
     by_contra! h
     let d := |a j - (x j - x (j+1))|
     have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr h)
     obtain ⟨N,hN⟩ := ha (d/3) (by positivity)
     let n := N+j+1
     have h₁ := abs_lt.mp (hN n (by dsimp [n]; omega) j)
     have h₂ := abs_lt.mp (hN n (by dsimp [n]; omega) (j+1))
     have hc := coeff a n j (by dsimp [n]; omega)
     dsimp [d] at *
     rcases le_total (a j - (x j - x (j+1))) 0 with hh|hh
     · rw [abs_of_nonpos hh] at hd h₁ h₂; linarith
     · rw [abs_of_nonneg hh] at hd h₁ h₂; linarith
 · intro f hf
   let b : Seq := fun n => if Even n then 1 else 0
   let a : Seq := fun n => b (n+1) - b n
   have aux : ∀ n j, P (s ∘ f) a n j = 0 ∧ f n < j ∨ ∃ k, P (s ∘ f) a n j = b n - b k := by
     intro n; induction n with
     | zero => intro j; exact Or.inr ⟨0, by simp [P]⟩
     | succ n ih =>
       intro j; rw [step]; by_cases h : j ≤ f n
       · simp only [Function.comp_apply,s,if_pos h,mul_one]; rcases ih j with ⟨_,hh⟩|⟨k,hk⟩
         · omega
         · exact Or.inr ⟨k, by rw [hk]; dsimp [a]; ring⟩
       · have z : ∀ m, f m < j → P (s ∘ f) a m j = 0 := by
           intro m; induction m with
           | zero => simp [P]
           | succ m ih => intro hm; have hm' := lt_trans (hf (Nat.lt_succ_self m)) hm; rw [step, ih hm']; simp [s, not_le.mpr hm']
         simp only [Function.comp_apply,s,if_neg h,mul_zero,add_zero,z n (by omega)]; exact Or.inr ⟨n+1, by ring⟩
   constructor
   · refine ⟨a, ⟨1, ?_⟩, ?_⟩
     · intro n j; rcases aux n j with ⟨hz,_⟩|⟨k,hk⟩
       · simp [hz]
       · rw [hk]; dsimp [b]; split_ifs <;> norm_num
     · rintro ⟨x,_,hx⟩; obtain ⟨N,hN⟩ := hx (1/3) (by norm_num)
       have h₁ := abs_lt.mp (hN N le_rfl 0); have h₂ := abs_lt.mp (hN (N+1) (by omega) 0)
       rw [step] at h₂; simp only [Function.comp_apply,s,Nat.zero_le,if_true,mul_one,a,b,Nat.even_add_one] at h₁ h₂; split_ifs at h₂ <;> linarith
   · refine ⟨LinearMap.proj 0, fun x _ M hM => hM 0, fun N => ⟨N, le_rfl, ?_, ?_⟩⟩
     · intro j; simp [s]; split_ifs <;> norm_num
     · change 1 ≤ |s (f N) 0|; simp [s]
