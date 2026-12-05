import OMAStatements.S_mo_384126
import Mathlib
open OMA.S_mo_384126
private theorem bounds {H X : Type*} [Group H] [MetricSpace X] [MulAction H X] {o : X} (D : Data H X o) (h : H) : (wl (gens D) h : ℝ) ≤ dist o (h • o) + 1 ∧ dist o (h • o) ≤ (2*D.R+1)*wl (gens D) h := by
  classical
  obtain ⟨n,f,hn,hn',h0,h1,hf,hs⟩ := D.subdivide o D.base _ (D.orbit h)
  choose k hk using fun i => D.dense _ (hf i)
  let p (i : ℕ) : H := if i = 0 then 1 else if i = n then h else k i
  have hp (i : ℕ) : dist (f i) (p i • o) ≤ D.R := by
    by_cases hi : i = 0
    · subst i; simpa [p,h0] using D.pos
    · by_cases hj : i = n
      · subst i; simpa [p,hi,h1] using D.pos
      · simpa [p,hi,hj] using hk i
  have step (i : ℕ) (hi : i < n) : (p i)⁻¹ * p (i+1) ∈ gens D := by
    change dist o (((p i)⁻¹ * p (i+1)) • o) ≤ _
    rw [← D.iso (p i)]; simp only [mul_smul, smul_inv_smul]
    have ha := hp i; rw [dist_comm] at ha
    linarith [hp (i+1), hs i hi, dist_triangle (p i • o) (f i) (p (i+1) • o), dist_triangle (f i) (f (i+1)) (p (i+1) • o)]
  have path (i : ℕ) (hi : i ≤ n) : spells (gens D) (p i) i := by
    induction i with
    | zero => exact ⟨[],by simp [p],by simp,by simp⟩
    | succ i ih =>
      obtain ⟨l,hl,hm,hh⟩ := ih (by omega)
      refine ⟨l ++ [(p i)⁻¹ * p (i+1)], by simp [hl], ?_, by simp; omega⟩
      intro a ha; simp only [List.mem_append,List.mem_singleton] at ha; rcases ha with ha|rfl
      · exact hm _ ha
      · exact step _ (by omega)
  have w := path n le_rfl
  have he : p n = h := by simp [p,Nat.ne_of_gt hn]
  rw [he] at w
  have ne : ({j | spells (gens D) h j} : Set ℕ).Nonempty := ⟨_,w⟩
  have low : wl (gens D) h ≤ n := Nat.sInf_le w
  constructor
  · exact (by exact_mod_cast low : (wl (gens D) h : ℝ) ≤ n).trans hn'
  · obtain ⟨l,hl,hm,hh⟩ := (Nat.sInf_mem ne : spells (gens D) h (wl (gens D) h))
    have est (v : List H) (hv : ∀ a ∈ v, a ∈ gens D) : dist o (v.prod • o) ≤ (2*D.R+1)*v.length := by
      induction v with
      | nil => simp
      | cons a v ih =>
        have ha : dist o (a • o) ≤ 2*D.R+1 := hv a (by simp)
        have hb := ih (fun x hx => hv x (by simp [hx]))
        have ht := dist_triangle o (a • o) (a • (v.prod • o)); rw [D.iso] at ht
        simp only [List.prod_cons,mul_smul,List.length_cons,Nat.cast_add,Nat.cast_one]; linarith
    have ht := est l hm; rw [hl] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by linarith [D.pos]))
theorem OMA.solution : type_of% @OMA.S_mo_384126.main := by
  intro H G X _ _ _ _ _ _ o D E ρ _ compat _ _
  let L := 2*D.R+2*E.R+2
  have hL : 1 ≤ L := by dsimp [L]; linarith [D.pos,E.pos]
  refine ⟨L,hL,?_⟩
  intro a b
  obtain ⟨A,A'⟩ := bounds D (a⁻¹*b); have B := bounds E (ρ (a⁻¹*b)); rw [compat] at B
  simp only [map_mul,map_inv] at B
  obtain ⟨B,B'⟩ := B
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < L)]; dsimp [L]; nlinarith [mul_nonneg D.pos (Nat.cast_nonneg (wl (gens E) ((ρ a)⁻¹*ρ b)) : (0:ℝ) ≤ _),D.pos,E.pos]
  · dsimp [L]; nlinarith [mul_nonneg E.pos (Nat.cast_nonneg (wl (gens D) (a⁻¹*b)) : (0:ℝ) ≤ _)]
