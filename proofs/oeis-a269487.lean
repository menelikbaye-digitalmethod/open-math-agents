import OMAStatements.S_oeis_a269487

/-! Hardin's words and Kotěšovec's conjecture in OEIS A269487.
Each excluded word exhibits two disjoint equal-letter pairs of consecutive positions
with letters differing by one. Keeping the two starting positions, an orientation
and the remaining n−3 letters reconstructs that word. The resulting bound on their
proportion tends to zero. -/

namespace RepeatedWordCount
open OMA.S_oeis_a269487

structure Positions (n : ℕ) where
  left : Fin n
  leftNext : Fin n
  right : Fin n
  rightNext : Fin n
  firstStep : leftNext.val = left.val+1
  secondStep : rightNext.val = right.val+1
  gap : leftNext < right

def starts {n : ℕ} (p : Positions n) := (p.left,p.right)

theorem starts_injective (n : ℕ) : Function.Injective (@starts n) := by
  rintro ⟨i,i',j,j',hi,hj,hg⟩ ⟨k,k',l,l',hk,hl,hg'⟩ he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have : i'=k' := Fin.ext (hi.trans hk.symm)
  have : j'=l' := Fin.ext (hj.trans hl.symm)
  subst_vars
  rfl

instance (n : ℕ) : Finite (Positions n) := Finite.of_injective _ (starts_injective n)

def omitted {n : ℕ} (p : Positions n) : Finset (Fin n) :=
  {p.leftNext,p.right,p.rightNext}

theorem omitted_card {n : ℕ} (p : Positions n) : (omitted p).card = 3 := by
  have h : p.right < p.rightNext := by
    change p.right.val < p.rightNext.val
    have := p.secondStep
    omega
  simp [omitted, ne_of_lt p.gap, ne_of_lt h, ne_of_lt (lt_trans p.gap h)]

theorem left_kept {n : ℕ} (p : Positions n) : p.left ∉ omitted p := by
  have h : p.left < p.leftNext := by
    change p.left.val < p.leftNext.val
    have := p.firstStep
    omega
  have j : p.right < p.rightNext := by
    change p.right.val < p.rightNext.val
    have := p.secondStep
    omega
  simp [omitted,ne_of_lt h,ne_of_lt (lt_trans h p.gap),ne_of_lt (lt_trans (lt_trans h p.gap) j)]

noncomputable def keptEquiv {n : ℕ} (p : Positions n) :
    {i : Fin n // i ∉ omitted p} ≃ Fin (n-3) := by
  classical
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_subtype_compl]
  simp [omitted_card]

noncomputable def retain {n : ℕ} (p : Positions n) (w : Fin n → Fin (n+1)) :
    Fin (n-3) → Fin (n+1) :=
  fun i => w (((keptEquiv p).symm i).val)

def Fits {n : ℕ} (p : Positions n) (up : Bool) (w : Fin n → Fin (n+1)) : Prop :=
  w p.left = w p.leftNext ∧ w p.right = w p.rightNext ∧
  (if up then (w p.right).val = (w p.left).val+1 else (w p.left).val = (w p.right).val+1)

theorem detect {n : ℕ} (w : Fin n → Fin (n+1)) (h : ¬ Good w) :
    ∃ z : Positions n × Bool, Fits z.1 z.2 w := by
  classical
  unfold Good at h
  push Not at h
  obtain ⟨i,j,hij,⟨i',hi,he⟩,⟨j',hj,hf⟩,_,hd⟩ := h
  have hv : (w i).val ≠ (w j).val := by
    intro e
    simp [e] at hd
  have hg : i' < j := by
    have ha : i.val < j.val := hij
    have hb : i' ≠ j := by
      rintro rfl
      exact hv (congrArg Fin.val he)
    change i'.val < j.val
    have hc : i'.val ≠ j.val := fun e => hb (Fin.ext e)
    omega
  let p : Positions n := ⟨i,i',j,j',hi,hj,hg⟩
  unfold Nat.dist at hd
  by_cases cmp : (w i).val ≤ (w j).val
  · refine ⟨(p,true),he,hf,?_⟩
    change (w j).val = (w i).val+1
    omega
  · refine ⟨(p,false),he,hf,?_⟩
    change (w i).val = (w j).val+1
    omega

theorem recover {n : ℕ} {p : Positions n} {up : Bool} {w v : Fin n → Fin (n+1)}
    (hw : Fits p up w) (hv : Fits p up v) (h : retain p w = retain p v) : w = v := by
  have kept (i : Fin n) (hi : i ∉ omitted p) : w i = v i := by
    have hh := congrFun h (keptEquiv p ⟨i,hi⟩)
    simpa [retain] using hh
  have left := kept p.left (left_kept p)
  have right : w p.right = v p.right := by
    apply Fin.ext
    have e := congrArg Fin.val left
    rcases hw with ⟨_,_,hw⟩
    rcases hv with ⟨_,_,hv⟩
    cases up <;> simp at hw hv <;> omega
  funext i
  by_cases hi : i ∈ omitted p
  · simp only [omitted,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact hw.1.symm.trans (left.trans hv.1)
    · exact right
    · exact hw.2.1.symm.trans (right.trans hv.2.1)
  · exact kept i hi

theorem bad_bound (n : ℕ) :
    Nat.card {w : Fin n → Fin (n+1) // ¬ Good w} ≤ n^2 * 2 * (n+1)^(n-3) := by
  classical
  let Bad := {w : Fin n → Fin (n+1) // ¬ Good w}
  let witness (w : Bad) := (detect w.val w.property).choose
  have fits (w : Bad) : Fits (witness w).1 (witness w).2 w.val :=
    (detect w.val w.property).choose_spec
  let encode (w : Bad) := (witness w,retain (witness w).1 w.val)
  have hinj : Function.Injective encode := by
    intro u v h
    have hpos : witness u = witness v := congrArg Prod.fst h
    have words : retain (witness u).1 u.val = retain (witness u).1 v.val := by
      have hs : retain (witness u).1 u.val = retain (witness v).1 v.val := congrArg Prod.snd h
      simpa only [← hpos] using hs
    exact Subtype.ext (recover (fits u) (hpos ▸ fits v) words)
  have h : Nat.card Bad ≤ Nat.card ((Positions n × Bool) × (Fin (n-3) → Fin (n+1))) :=
    Nat.card_le_card_of_injective _ hinj
  have p : Nat.card (Positions n) ≤ n^2 := by
    simpa only [Nat.card_prod,Nat.card_fin,pow_two] using
      Nat.card_le_card_of_injective _ (starts_injective n)
  have two : Nat.card Bool = 2 := by simp
  simp only [Nat.card_prod,Nat.card_fun,Nat.card_fin,two] at h
  change Nat.card Bad ≤ _
  calc
    _ ≤ _ := h
    _ ≤ _ := by gcongr

end RepeatedWordCount

namespace RepeatedWordCount
open OMA.S_oeis_a269487 Filter Topology

private theorem split_count (n : ℕ) :
    a n + Nat.card {w : Fin n → Fin (n+1) // ¬ Good w} = (n+1)^n := by
  classical
  unfold a
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl]
  have h := Fintype.card_subtype_le (@Good n)
  simp only [Fintype.card_fun,Fintype.card_fin] at h ⊢
  omega

theorem limit_of_bound
    (bound : ∀ n : ℕ, Nat.card {w : Fin n → Fin (n+1) // ¬ Good w}
      ≤ n^2*2*(n+1)^(n-3)) : type_of% @OMA.S_oeis_a269487.main := by
  let r (n : ℕ) := (a n : ℝ) / ((n : ℝ)+1)^n
  have upper (n : ℕ) : r n ≤ 1 := by
    have h : a n ≤ (n+1)^n := by have := split_count n; omega
    have hr : (a n : ℝ) ≤ ((n : ℝ)+1)^n := by exact_mod_cast h
    exact (div_le_one (by positivity)).mpr hr
  have lower (n : ℕ) (hn : 3 ≤ n) : 1 - 2/((n : ℝ)+1) ≤ r n := by
    have h := split_count n
    have hb := bound n
    have total : (n+1)^n ≤ a n + n^2*2*(n+1)^(n-3) := by omega
    have realtot : ((n : ℝ)+1)^n ≤ (a n : ℝ)+(n : ℝ)^2*2*((n : ℝ)+1)^(n-3) := by
      exact_mod_cast total
    have base : (0 : ℝ) < n+1 := by positivity
    have power : ((n : ℝ)+1)^n = ((n : ℝ)+1)^(n-3)*((n : ℝ)+1)^3 := by
      rw [← pow_add,Nat.sub_add_cancel hn]
    apply (le_div_iff₀ (pow_pos base _)).mpr
    have hn2 : (n : ℝ)^2 ≤ ((n : ℝ)+1)^2 := by nlinarith
    have mul := mul_le_mul_of_nonneg_right hn2 (show 0 ≤ 2*((n : ℝ)+1)^(n-3) by positivity)
    rw [power] at realtot ⊢
    have eq : (1-2/((n : ℝ)+1))*(((n : ℝ)+1)^(n-3)*((n : ℝ)+1)^3) =
        ((n : ℝ)+1)^(n-3)*((n : ℝ)+1)^3-2*((n : ℝ)+1)^(n-3)*((n : ℝ)+1)^2 := by
      field_simp
    rw [eq]
    linarith only [realtot,mul]
  have rlim : Tendsto r atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => 2 / ((n : ℝ)+1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := r)
      (g := fun n : ℕ => 1-2/((n : ℝ)+1)) (h := fun _ => (1:ℝ))
    · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hh)
    · exact tendsto_const_nhds
    · exact Filter.eventually_atTop.2 ⟨3,fun n hn => lower n hn⟩
    · exact Filter.Eventually.of_forall upper
  have prod := rlim.mul (Real.tendsto_one_add_div_pow_exp 1)
  rw [one_mul] at prod
  apply prod.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change (a n : ℝ) / ((n : ℝ)+1)^n * (1+1/(n : ℝ))^n = _
  rw [show (1+1/(n : ℝ)) = ((n : ℝ)+1)/n by field_simp,div_pow]
  field_simp

end RepeatedWordCount
theorem OMA.solution : type_of% @OMA.S_oeis_a269487.main :=
  RepeatedWordCount.limit_of_bound RepeatedWordCount.bad_bound
