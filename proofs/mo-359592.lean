import OMAStatements.S_mo_359592
import Mathlib
open OMA.S_mo_359592

theorem OMA.solution : type_of% @OMA.S_mo_359592.main := by
  classical
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let d : ℝ := (m:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  let t : ℝ := (m:ℝ)/d
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hd.le
  have htd : t*d = m := div_mul_cancel₀ _ hd.ne'
  have ht1 : t < 1 := by change (m:ℝ)/d < 1; apply (div_lt_iff₀ hd).2; dsimp [d]; linarith
  have hg (k : ℕ) (hk : k ≤ m) : ProductAt (m+1) ((k:ℝ)/d*t) := by
    refine ⟨k,m+1,m,m+1,by omega,le_rfl,by omega,le_rfl,?_⟩
    simp [d,t]
  have ex (a : ℝ) (ha : 0 ≤ a) : ∃ z, IsGreatest {x | ProductAt (m+1) x ∧ x ≤ a} z := by
    let S := {x | ProductAt (m+1) x ∧ x ≤ a}
    let f (i : Fin (m+2) × Fin (m+2) × Fin (m+2) × Fin (m+2)) : ℝ := (i.1.val:ℝ)/i.2.1.val * ((i.2.2.1.val:ℝ)/i.2.2.2.val)
    have hf : S.Finite := (Set.finite_range f).subset (by
      rintro x ⟨⟨p,q,r,s,hp,hq,hr,hs,rfl⟩,_⟩
      exact ⟨(⟨p,by omega⟩,⟨q,by omega⟩,⟨r,by omega⟩,⟨s,by omega⟩),rfl⟩)
    have h0 : 0 ∈ S := ⟨by simpa using hg 0 (Nat.zero_le m), ha⟩
    have hne : hf.toFinset.Nonempty := ⟨0,hf.mem_toFinset.mpr h0⟩
    exact ⟨_, hf.mem_toFinset.mp (Finset.max'_mem _ hne), fun x hx => Finset.le_max' _ _ (hf.mem_toFinset.mpr hx)⟩
  have cap {x} (hx : ProductAt (m+1) x) : x ≤ t^2 := by
    obtain ⟨p,q,r,s,hp,hq,hr,hs,rfl⟩ := hx
    have frac (i j : ℕ) (h : i < j) (hj : j ≤ m+1) : (i:ℝ)/j ≤ t := by
      have h1 : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      have h2 : (j:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hj
      have hjpos : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      apply (div_le_div_iff₀ hjpos hd).2
      dsimp [d]; nlinarith [mul_nonneg (show (0:ℝ) ≤ j-i-1 by linarith) (Nat.cast_nonneg m)]
    rw [pow_two]; exact mul_le_mul (frac p q hp hq) (frac r s hr hs) (by positivity) ht
  have eqn : 1 - (((↑(m+1:ℕ):ℝ)-1)/↑(m+1:ℕ))^2 = 1-t^2 := by simp [t,d]
  rw [eqn]
  refine ⟨fun a ha _ => ex a ha.le, ?_, ?_⟩
  · rintro e ⟨a,ha,ha1,z,hz,rfl⟩
    let P := fun k : ℕ => (k:ℝ)/d*t ≤ a
    let k := Nat.findGreatest P m
    have hk : k ≤ m := Nat.findGreatest_le _
    have hP : P k := Nat.findGreatest_spec (Nat.zero_le m) (by simpa [P] using ha.le)
    have hz' := hz.2 (show (k:ℝ)/d*t ∈ {x | ProductAt (m+1) x ∧ x ≤ a} from ⟨hg k hk,hP⟩)
    by_cases h : k = m
    · rw [h] at hz'; change t*t ≤ z at hz'; nlinarith
    · have hnext : ¬ P (k+1) := fun hh => (by have := Nat.le_findGreatest (show k+1 ≤ m by omega) hh; change k+1 ≤ k at this; omega)
      change ¬ ((↑(k+1:ℕ):ℝ)/d*t ≤ a) at hnext
      push Not at hnext
      have hid : 1/d = 1-t := by apply (div_eq_iff hd.ne').2; dsimp [d] at htd ⊢; nlinarith
      rw [Nat.cast_add,Nat.cast_one,add_div,add_mul,hid] at hnext
      nlinarith
  · intro b hb
    by_contra! h
    let a := (max 0 (b+t^2)+1)/2
    have hm : max 0 (b+t^2) < (1:ℝ) := max_lt (by norm_num) (by linarith)
    have ha : 0 < a := by dsimp [a]; linarith [le_max_left (0:ℝ) (b+t^2)]
    have ha1 : a < 1 := by dsimp [a]; linarith
    obtain ⟨z,hz⟩ := ex a ha.le
    have hu := hb (show a-z ∈ Errors (m+1) from ⟨a,ha,ha1,z,hz,rfl⟩)
    have hc := cap hz.1.1
    dsimp [a] at hu; linarith [le_max_right (0:ℝ) (b+t^2)]