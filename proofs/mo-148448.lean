import OMAStatements.S_mo_148448
import Mathlib
open OMA.S_mo_148448 Finset
variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
private lemma monoStep {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) : step G f x ≤ step G g x := div_le_div_of_nonneg_right (sum_le_sum fun y _ => h y) (by positivity)
private lemma sumStep (hd : ∀ x, 0 < G.degree x) (x : V) (f g : V → ℝ) (a b c : ℝ) : step G (fun y => a + b * f y - c * g y) x = a + b * step G f x - c * step G g x := by
 classical
 simp only [step, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, ← mul_sum]
 field_simp [Nat.ne_of_gt (hd x)] <;> ring
private lemma nxt (k : ℕ) (f : V → ℝ) : walk G (k+1) f = step G (walk G k f) := Function.iterate_succ_apply' _ _ _
theorem OMA.solution : type_of% @OMA.S_mo_148448.main := by
 classical
 intro V G _ o hc hd hr
 let d : V → ℝ := fun x => G.dist o x
 let A : V → ℝ := atom o
 let p : ℝ := step G (step G A) o
 have ha (x : V) : 0 ≤ A x := by simp [A,atom]; split <;> norm_num
 have hs {f : V → ℝ} (h : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ step G f x := div_nonneg (sum_nonneg fun y _ => h y) (by positivity)
 have hp : 0 < p := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset o).card by simpa using hd o)
  apply div_pos _ (by exact_mod_cast hd o)
  apply sum_pos' (fun z _ => hs ha z)
  refine ⟨y,hy,div_pos ?_ (by exact_mod_cast hd y)⟩
  apply sum_pos' (fun z _ => ha z)
  exact ⟨o, (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm, by simp [A,atom]⟩
 have edge (x y : V) (h : G.Adj x y) : d y ≤ d x + 1 := by
  have t : G.dist o y ≤ G.dist o x + G.dist x y := hc.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at t
  dsimp [d]; exact_mod_cast t
 let F : V → ℝ := fun x => d x + A x
 have drift (x : V) : step G F x ≤ 1 + F x - step G A x := by
  have aux (y) (hy : y ∈ G.neighborFinset x) : F y ≤ 1 + F x - A y := by
   have h := (G.mem_neighborFinset _ _).mp hy
   by_cases he : y = o
   · subst y
     have hh := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
     simp [F,d,hh,A,atom,h.ne]
   · have t := edge x y h
     have z : A y = 0 := by simp [A,atom,he]
     dsimp [F]; rw [z]; linarith [ha x]
  calc step G F x ≤ step G (fun y => (1 + F x) + 0 * F y - 1 * A y) x := by apply div_le_div_of_nonneg_right _ (by positivity); apply sum_le_sum; simpa using aux
       _ = _ := by rw [sumStep hd]; ring
 have charge (x : V) : p * A x ≤ step G (step G A) x := by
  by_cases h : x = o
  · subst x; simp [A,atom,p]
  · simpa [A,atom,h] using hs (hs ha) x
 let H : V → ℝ := fun x => F x - step G A x
 have bound (x : V) : step G H x ≤ 1 + H x - p * A x := by
  have eqn := sumStep (G:=G) hd x F (step G A) 0 1 1
  simp only [zero_add,one_mul] at eqn
  change step G (fun y => F y - step G A y) x ≤ _
  rw [eqn]; dsimp only [H]; linarith [drift x,charge x]
 let S (n : ℕ) (x : V) := ∑ k ∈ range n, walk G k A x
 have est (n : ℕ) (x : V) : walk G n H x ≤ n + H x - p * S n x := by
  induction n generalizing x with
  | zero => simp [walk,S]
  | succ n ih =>
   rw [nxt]; refine (monoStep (fun y => ih y) x).trans ?_
   rw [show step G (fun y => (n:ℝ) + H y - p * S n y) x = _ by simpa using sumStep (G:=G) hd x H (S n) n 1 p]
   have eqn : S (n+1) x = A x + step G (S n) x := by
    simp only [S, sum_range_succ', nxt, step]; rw [add_comm, ← sum_div, sum_comm]; rfl
   rw [eqn,Nat.cast_succ]; linarith [bound x]
 have comp (n : ℕ) (x : V) : walk G n d x ≤ 1 + walk G n H x := by
  induction n generalizing x with
  | zero =>
   have t := monoStep (G:=G) (g:=fun _ => 1) (fun y => show A y ≤ 1 by simp [A,atom]; split <;> norm_num) x
   have z : step G (fun _ => 1) x = 1 := by simp [step,(hd x).ne']
   rw [z] at t
   change d x ≤ 1 + (d x + A x - step G A x); linarith [ha x]
  | succ n ih => rw [nxt,nxt]; refine (monoStep (fun y => ih y) x).trans ?_; simpa using (sumStep (G:=G) hd x (walk G n H) H 1 1 0).le
 intro C
 obtain ⟨N,hN⟩ := hr ((C+1+H o)/p)
 refine ⟨N,fun n hn => ?_⟩
 have posW (k : ℕ) (x : V) : 0 ≤ walk G k A x := by induction k generalizing x with | zero => exact ha x | succ k ih => rw [nxt]; exact hs ih x
 have hSn : S N o ≤ S n o := sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => posW i o)
 have t := (div_le_iff₀ hp).mp (hN.trans hSn)
 change walk G n d o ≤ _
 linarith [est n o,comp n o]
