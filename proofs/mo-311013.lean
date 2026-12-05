import OMAStatements.S_mo_311013
import Mathlib
open OMA.S_mo_311013 Set Filter Topology
private def castQ (q : ℚ × ℚ) : Plane := (q.1,q.2)
private theorem denseQ : DenseRange castQ := by
  apply DenseRange.prodMap <;> intro x <;> rw [Metric.mem_closure_iff] <;> intro ε he <;> obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+ε by linarith) <;> exact ⟨_,⟨q,rfl⟩, by rw [Real.dist_eq,abs_of_neg (by linarith)]; linarith⟩
private theorem formula (f h : Plane → ℝ) (hf : Continuous f) (hh : Continuous h) (fn : ∀ t, 0 ≤ f t) (hb : ∀ t, h t ≤ 1) (p : Plane) (hp : p ∈ tri) (hz : f p = 0) (hu : ∀ t ∈ tri, f t = 0 → t = p) : coord f h = h p := by
  let F : Plane → ℝ := fun t => f t + max 0 (-t.1) + max 0 (-t.2) + max 0 (t.1+t.2-1)
  have Fc : Continuous F := by unfold F; fun_prop
  have Fp : F p = 0 := by rcases hp with ⟨a,b,c⟩; simp [F,hz,max_eq_left (neg_nonpos.mpr a),max_eq_left (neg_nonpos.mpr b),max_eq_left (by linarith : p.1+p.2-1 ≤ 0)]
  have Fn (t) : 0 ≤ F t := by dsimp [F]; positivity [fn t]
  let H (n : ℕ) (t : Plane) := h t - n * F t
  let S (n : ℕ) := ⨆ q, H n (castQ q)
  have bd n : BddAbove (range (fun q => H n (castQ q))) := by use 1; rintro _ ⟨q,rfl⟩; dsimp [H]; linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (Fn (castQ q)),hb (castQ q)]
  have low n : h p ≤ S n := by
    have hc : Continuous (H n) := by unfold H; fun_prop
    have all : ∀ t, H n t ≤ S n := fun t => denseQ.induction_on t (isClosed_le hc continuous_const) (fun q => le_ciSup (bd n) q)
    simpa [H,Fp] using all p
  change (⨅ n, S n) = h p
  apply le_antisymm _ (le_ciInf low)
  by_contra! bad
  obtain ⟨d,hd,hd'⟩ := exists_between bad
  have ex (n : ℕ) : ∃ q, d < H n (castQ q) := by
    by_contra! hn
    have := (ciInf_le (show BddBelow (range S) from ⟨h p, by rintro _ ⟨i,rfl⟩; exact low i⟩) n).trans (ciSup_le hn)
    linarith
  choose q hq using ex
  let t (n : ℕ) := castQ (q (n+1))
  have est (n : ℕ) : ((n:ℝ)+1)*F (t n) ≤ 1-d := by have hh' := hq (n+1); change d < h (t n) - ↑(n+1) * F (t n) at hh'; push_cast at hh'; linarith [hb (t n)]
  have sm n : F (t n) ≤ 1-d := by nlinarith [est n,mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (Fn (t n))]
  let K := |d|+5
  have box n : t n ∈ Icc (-K,-K) (2*K,2*K) := by
    have a := sm n; dsimp [F] at a
    have b := fn (t n); have e := le_abs_self d; have e' := neg_abs_le d
    have u := le_max_right 0 (-(t n).1); have v := le_max_right 0 (-(t n).2); have w := le_max_right 0 ((t n).1+(t n).2-1)
    have i := le_max_left 0 (-(t n).1); have j := le_max_left 0 (-(t n).2); have k := le_max_left 0 ((t n).1+(t n).2-1)
    change (-K ≤ (t n).1 ∧ -K ≤ (t n).2) ∧ ((t n).1 ≤ 2*K ∧ (t n).2 ≤ 2*K); dsimp [K]; constructor <;> constructor <;> linarith
  obtain ⟨v,_,s,hs,ht⟩ := isCompact_Icc.tendsto_subseq box
  have lim := (Fc.tendsto v).comp ht
  have zero : F v = 0 := by
    apply le_antisymm _ (Fn v)
    by_contra! pos
    have ev := lim.eventually_const_le (show F v/2 < F v by linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ev
    obtain ⟨m,hm⟩ := exists_nat_gt ((1-d)/(F v/2))
    let i := max N m
    have hi : m ≤ s i := (le_max_right _ _).trans (hs.id_le i)
    have h1 := hN i (le_max_left _ _); change F v/2 ≤ F (t (s i)) at h1
    have h2 := (div_lt_iff₀ (by positivity : 0 < F v/2)).mp hm
    have h3 : (m:ℝ) ≤ s i := by exact_mod_cast hi
    nlinarith [est (s i),mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (s i)),mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ F v/2),Fn (t (s i))]
  dsimp [F] at zero
  have a := fn v; have b := le_max_left 0 (-v.1); have c := le_max_left 0 (-v.2); have e := le_max_left 0 (v.1+v.2-1)
  have eq := hu v ⟨by linarith [le_max_right 0 (-v.1)],by linarith [le_max_right 0 (-v.2)],by linarith [le_max_right 0 (v.1+v.2-1)]⟩ (by linarith)
  have fin : d ≤ h v := ge_of_tendsto ((hh.tendsto v).comp ht) (Eventually.of_forall (fun i => by change d ≤ h (t (s i)); have hh' := hq (s i+1); change d < h (t (s i)) - _ * F (t (s i)) at hh'; linarith [mul_nonneg (Nat.cast_nonneg (s i+1) : (0:ℝ) ≤ ↑(s i+1)) (Fn (t (s i)))]))
  rw [eq] at fin; linarith

theorem OMA.solution : type_of% @OMA.S_mo_311013.main := by
  intro g x y z _ _ _ _ _ p hp hz hu
  have hc : Continuous (err g x y z) := by unfold err len; fun_prop
  have hn t : 0 ≤ err g x y z t := by unfold err; positivity
  rcases hp with ⟨a,b,c⟩
  constructor <;> rw [formula _ _ hc (by fun_prop) hn (fun _ => max_le (by norm_num) (min_le_left ..)) p ⟨a,b,c⟩ hz hu] <;> simp [min_eq_right (by linarith : p.1 ≤ 1),min_eq_right (by linarith : p.2 ≤ 1),max_eq_right a,max_eq_right b]
